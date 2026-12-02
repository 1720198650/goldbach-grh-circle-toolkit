#!/usr/bin/env python3
"""Static security & integrity guard for goldbach-grh-circle-toolkit main branch."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

LF_EXTS = {".lean", ".py", ".sh", ".yml", ".yaml"}
FORBIDDEN_EXTS = {".olean", ".ilean", ".exe", ".dll", ".so", ".dylib", ".pem", ".key", ".p12", ".pfx"}
FORBIDDEN_FILENAMES = {".env", ".env.local", ".env.production", "id_rsa", "id_ed25519", "credentials.json"}
MAX_FILE_BYTES = 10 * 1024 * 1024  # 10 MB
BYTECODE_EXTS = {".pyc", ".pyo"}

# Split token prefixes to avoid self-matching
SECRET_PATTERNS = [
    ("GitHub Classic PAT", re.compile(r"\b" + "gh" + r"p_[A-Za-z0-9]{20,}\b")),
    ("GitHub Fine-Grained PAT", re.compile(r"\b" + "github_" + r"pat_[A-Za-z0-9_]{20,}\b")),
    ("GitHub OAuth Token", re.compile(r"\b" + "gh" + r"o_[A-Za-z0-9]{20,}\b")),
    ("GitHub App Token", re.compile(r"\b" + "gh" + r"s_[A-Za-z0-9]{20,}\b")),
    ("OpenAI/API Secret Key", re.compile(r"\b" + "sk" + r"-[A-Za-z0-9_-]{24,}\b")),
    ("Private Key Header", re.compile(r"-----BEGIN " + r"(?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----")),
]

VERIFIED_LEAN_PREFIXES = (
    "lean/GoldbachCircleToolkit/",
    "lean/TwistedPrimeSumGRH/",
)
VERIFIED_LEAN_FILES = {
    "lean/Examples.lean",
}
HANDOFF_LEAN_PREFIXES = (
    "research_handoff/",
    "docs/attempts/",
)

# Verified Lean (Tier-1/2 core): zero sorry/admit/axioms/unsafe/kernel-trust escapes
# and zero compile-time meta-execution / IO primitives.
FORBIDDEN_LEAN_RE = re.compile(
    r"\b(sorry|admit|native_decide|sorryAx|ofReduceBool|trustCompiler)\b"
    r"|\b(axiom|unsafe|implemented_by|extern)\b"
    r"|\b(run_cmd|builtin_initialize|initialize)\b"
    r"|#eval\b"
    r"|\bIO\.(Process|FS|getEnv)\b",
    re.MULTILINE,
)

# Research sandbox Lean (research_handoff/, docs/attempts/): permit research proofs /
# decide +kernel, but still block compile-time RCE / IO primitives and unsafe/FFI/kernel-trust escapes.
HANDOFF_LEAN_FORBIDDEN_RE = re.compile(
    r"\b(sorryAx|ofReduceBool|trustCompiler|unsafe|implemented_by|extern)\b"
    r"|\b(run_cmd|builtin_initialize|initialize)\b"
    r"|#eval\b"
    r"|\bIO\.(Process|FS|getEnv)\b",
    re.MULTILINE,
)

WORKFLOW_USES_RE = re.compile(
    r"""^\s*-?\s*uses:\s*(?:["']([^"'#]+)["']|([^\s#]+))""",
    re.MULTILINE,
)
FULL_SHA_RE = re.compile(r"^[0-9a-f]{40}$")
DOCKER_DIGEST_RE = re.compile(r"@sha256:[0-9a-f]{64}$")
WORKFLOW_WRITE_PERMS_RE = re.compile(
    r"""(?:^\s*permissions\s*:\s*["']?write-all["']?(?:\s*(?:#.*)?)?$)"""
    r"""|(?:^\s*[a-z][a-z-]*\s*:\s*["']?write["']?(?:\s*(?:#.*)?)?$)"""
    r"""|(?:\bpermissions\s*:\s*\{[^}\n]*:\s*["']?write["']?\b)""",
    re.MULTILINE,
)


def _char_literal_end(src: str, i: int) -> int | None:
    """Return the index just past a Lean char literal starting at i, if any.

    Handles simple chars, backslash escapes and unicode escapes. Returns None when
    the apostrophe is an identifier suffix (e.g. h') rather than a literal.
    """
    n = len(src)
    j = i + 1
    if j >= n:
        return None
    if src[j] == "\\":
        j += 2
        if j - 1 < n and src[j - 1] == "u" and j < n and src[j] == "{":
            close = src.find("}", j + 1)
            if close == -1:
                return None
            j = close + 1
    else:
        if src[j] in ("'", "\n"):
            return None
        j += 1
    return j + 1 if j < n and src[j] == "'" else None


def _raw_string_end(src: str, i: int) -> int | None:
    """Return the index just past a Lean raw string at i, or None if this is not one.

    Lean raw strings are r"..." / r#"..."# / r##"..."##: backslashes are literal
    text and the closing delimiter is a quote followed by the same number of
    '#' characters as the opener.  Treating one as an ordinary string lets a
    quote inside it desynchronise the scanner and hide later tokens.
    """
    if src[i] != "r":
        return None
    if i > 0 and (src[i - 1].isalnum() or src[i - 1] in "_'!?."):
        return None
    n = len(src)
    j = i + 1
    while j < n and src[j] == "#":
        j += 1
    if j >= n or src[j] != '"':
        return None
    hashes = j - i - 1
    closing = '"' + "#" * hashes
    end = src.find(closing, j + 1)
    if end == -1:
        return None
    return end + len(closing)


def _is_interpolated_quote(src: str, i: int) -> bool:
    """True if the opening quote at i belongs to a Lean interpolated string (`<id>!"..."`)."""
    return i >= 2 and src[i - 1] == "!" and (src[i - 2].isalnum() or src[i - 2] in "_'?")


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean 4 comments, char/raw/plain strings, and guillemet identifiers while
    preserving executable code inside interpolated string `{...}` holes.

    Uses an explicit stack (`interp_stack`) so arbitrarily nested interpolated
    strings (e.g. `s!"outer { s!"inner {1}" } tail"`), record braces, comments,
    character literals (`'}'`), and raw strings inside holes never desynchronise
    the scanner.
    """
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0  # nested block comment depth
    in_str = False
    str_interp = False  # current string is an interpolated string literal
    interp_stack: list[int] = []  # open brace depth for each enclosing interpolated hole

    while i < n:
        if depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if src[i] == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
            elif str_interp and src[i] == "{":
                interp_stack.append(1)
                in_str = False
                str_interp = False
                out.append("{")
                i += 1
            elif src[i] == '"':
                in_str = False
                str_interp = False
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == "\u00ab":
                close = src.find("\u00bb", i + 1)
                if close == -1:
                    out.append(src[i])
                    i += 1
                else:
                    inner = src[i + 1 : close]
                    # Preserve identifier characters so Lean guillemet escapes like
                    # `«sorryAx»`, `Lean.«ofReduceBool»`, or `IO.«Process»` stay
                    # visible to FORBIDDEN_LEAN_RE, while sanitizing punctuation
                    # so quotes/braces/comments inside guillemets cannot desync the lexer.
                    out.append(
                        "".join(ch if (ch.isalnum() or ch in "_.\n") else "_" for ch in inner)
                    )
                    i = close + 1
            elif src[i] == "r":
                raw_end = _raw_string_end(src, i)
                if raw_end is None:
                    out.append(src[i])
                    i += 1
                else:
                    out.append('r""')
                    out.append("\n" * src.count("\n", i, raw_end))
                    i = raw_end
            elif src[i] == "'" and (i == 0 or not (src[i - 1].isalnum() or src[i - 1] in "_'!?")):
                char_end = _char_literal_end(src, i)
                if char_end is None:
                    out.append(src[i])
                    i += 1
                else:
                    out.append("''")
                    i = char_end
            elif src[i] == '"':
                in_str = True
                str_interp = _is_interpolated_quote(src, i)
                out.append('""')
                i += 1
            elif interp_stack and src[i] == "{":
                interp_stack[-1] += 1
                out.append("{")
                i += 1
            elif interp_stack and src[i] == "}":
                interp_stack[-1] -= 1
                out.append("}")
                i += 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    in_str = True
                    str_interp = True
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def is_verified_lean(rel: str) -> bool:
    return rel in VERIFIED_LEAN_FILES or any(rel.startswith(p) for p in VERIFIED_LEAN_PREFIXES)


def is_handoff_lean(rel: str) -> bool:
    return any(rel.startswith(p) for p in HANDOFF_LEAN_PREFIXES)


def main() -> int:
    errors: list[str] = []
    checked = {"files": 0, "lean": 0, "py": 0, "json": 0, "workflows": 0}

    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT).as_posix()
        # Skip VCS metadata and interpreter bytecode caches. Both are gitignored but
        # still on disk after a local run, so counting them made the "scanned N files"
        # line depend on whether the guard had been run before.
        #
        # The bytecode skip stays deliberately narrow: matching "__pycache__" alone
        # would let a force-added `__pycache__/Evil.lean` or `__pycache__/id_rsa`
        # continue past every check below, so it only ever covers the .pyc/.pyo files
        # the interpreter writes into such a directory.
        if rel.startswith(".git/"):
            continue
        if "__pycache__" in path.parts and path.suffix.lower() in BYTECODE_EXTS:
            continue
        checked["files"] += 1

        # 1. Forbidden filenames / extensions / oversized blobs
        if path.name in FORBIDDEN_FILENAMES:
            errors.append(f"[FORBIDDEN FILE] {rel}")
        if path.suffix.lower() in FORBIDDEN_EXTS:
            errors.append(f"[FORBIDDEN EXT] {rel}")
        size = path.stat().st_size
        if size > MAX_FILE_BYTES:
            errors.append(f"[OVERSIZED FILE] {rel} ({size:,d} bytes > {MAX_FILE_BYTES:,d})")

        raw = path.read_bytes()

        # 2. Strict LF check
        if path.suffix.lower() in LF_EXTS and b"\r" in raw:
            errors.append(f"[CRLF LINE ENDINGS] {rel} (must use LF only)")

        # Skip text decoding on binary blobs if any
        if b"\x00" in raw[:8192]:
            continue
        text = raw.decode("utf-8", errors="replace")

        # 3. Secret scan
        for label, pat in SECRET_PATTERNS:
            if pat.search(text):
                errors.append(f"[POTENTIAL SECRET: {label}] {rel}")

        # 4. Python syntax check, in memory: py_compile would write a .pyc into
        # __pycache__, so the guard used to leave behind exactly the files it
        # then counted on the next run.
        if path.suffix == ".py":
            checked["py"] += 1
            try:
                # Compile the raw bytes, not the errors="replace" text: decoding with
                # replacement turns invalid UTF-8 into U+FFFD, which Python accepts
                # inside comments and string literals where py_compile would reject
                # the file outright. compile() honours PEP 263 on bytes and still
                # writes nothing.
                compile(raw, rel, "exec")
            except (SyntaxError, ValueError) as exc:
                errors.append(f"[PYTHON SYNTAX] {rel}: {exc}")

        # 5. JSON validity check
        if path.suffix == ".json":
            checked["json"] += 1
            try:
                json.loads(text)
            except json.JSONDecodeError as exc:
                errors.append(f"[INVALID JSON] {rel}: {exc}")

        # 6. Verified Lean soundness check (Tier-1) and handoff Lean safety check (Tier-2)
        if path.suffix == ".lean" and is_verified_lean(rel):
            checked["lean"] += 1
            cleaned = strip_lean_comments_and_strings(text)
            for m in FORBIDDEN_LEAN_RE.finditer(cleaned):
                line_no = cleaned.count("\n", 0, m.start()) + 1
                errors.append(f"[LEAN SOUNDNESS] {rel}:{line_no} contains forbidden token: {m.group(0).strip()!r}")
        elif path.suffix == ".lean" and is_handoff_lean(rel):
            checked["lean"] += 1
            cleaned = strip_lean_comments_and_strings(text)
            for m in HANDOFF_LEAN_FORBIDDEN_RE.finditer(cleaned):
                line_no = cleaned.count("\n", 0, m.start()) + 1
                errors.append(
                    f"[LEAN SAFETY] {rel}:{line_no} contains forbidden handoff token: {m.group(0).strip()!r}"
                )

        # 7. GitHub Actions workflow hardening check
        if rel.startswith(".github/workflows/") and path.suffix in {".yml", ".yaml"}:
            checked["workflows"] += 1
            if "pull_request_" + "target" in text:
                errors.append(f"[WORKFLOW SECURITY] {rel} uses dangerous pull_request_target trigger")
            if "workflow_" + "run" in text:
                errors.append(f"[WORKFLOW SECURITY] {rel} uses dangerous workflow_run trigger")
            for m in WORKFLOW_WRITE_PERMS_RE.finditer(text):
                line_no = text.count("\n", 0, m.start()) + 1
                errors.append(
                    f"[WORKFLOW PERMISSIONS] {rel}:{line_no} grants write permission: {m.group(0).strip()!r}"
                )
            for m in WORKFLOW_USES_RE.finditer(text):
                target = (m.group(1) or m.group(2)).strip()
                if target.startswith("./"):
                    continue  # local composite action, nothing to pin
                if target.startswith("docker://"):
                    if not DOCKER_DIGEST_RE.search(target):
                        errors.append(
                            f"[WORKFLOW PINNING] {rel}: docker action `{target}` must be pinned to @sha256:<64-hex>"
                        )
                    continue
                if "@" not in target:
                    errors.append(
                        f"[WORKFLOW PINNING] {rel}: action `{target}` is missing a SHA pin "
                        f"(append @<40-char commit SHA>)"
                    )
                    continue
                action_ref, ref_ver = target.rsplit("@", 1)
                if not FULL_SHA_RE.match(ref_ver):
                    errors.append(
                        f"[WORKFLOW PINNING] {rel}: action `{action_ref}@{ref_ver}` must be pinned to a full 40-char commit SHA"
                    )

    print(
        f"main-guard scanned {checked['files']} files "
        f"(lean={checked['lean']}, py={checked['py']}, json={checked['json']}, workflows={checked['workflows']})"
    )
    if errors:
        print(f"FAILED with {len(errors)} issue(s):", file=sys.stderr)
        for err in errors:
            print(f"  - {err}", file=sys.stderr)
        return 1

    print("PASS: all static security and integrity checks succeeded.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
