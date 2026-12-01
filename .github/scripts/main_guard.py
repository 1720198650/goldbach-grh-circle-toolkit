#!/usr/bin/env python3
"""Static security & integrity guard for goldbach-grh-circle-toolkit main branch."""
from __future__ import annotations

import json
import py_compile
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]

LF_EXTS = {".lean", ".py", ".sh", ".yml", ".yaml"}
FORBIDDEN_EXTS = {".olean", ".ilean", ".exe", ".dll", ".so", ".dylib", ".pem", ".key", ".p12", ".pfx"}
FORBIDDEN_FILENAMES = {".env", ".env.local", ".env.production", "id_rsa", "id_ed25519", "credentials.json"}
MAX_FILE_BYTES = 10 * 1024 * 1024  # 10 MB

# Split token prefixes to avoid self-matching
SECRET_PATTERNS = [
    ("GitHub Classic PAT", re.compile(r"\b" + "gh" + "p_[A-Za-z0-9]{20,}\b")),
    ("GitHub Fine-Grained PAT", re.compile(r"\b" + "github_" + "pat_[A-Za-z0-9_]{20,}\b")),
    ("GitHub OAuth Token", re.compile(r"\b" + "gh" + "o_[A-Za-z0-9]{20,}\b")),
    ("GitHub App Token", re.compile(r"\b" + "gh" + "s_[A-Za-z0-9]{20,}\b")),
    ("OpenAI/API Secret Key", re.compile(r"\b" + "sk" + "-[A-Za-z0-9]{24,}\b")),
    ("Private Key Header", re.compile(r"-----BEGIN " + r"(?:RSA |EC |OPENSSH |DSA )?PRIVATE KEY-----")),
]

VERIFIED_LEAN_PREFIXES = (
    "lean/GoldbachCircleToolkit/",
    "lean/TwistedPrimeSumGRH/",
)
VERIFIED_LEAN_FILES = {
    "lean/Examples.lean",
}

FORBIDDEN_LEAN_RE = re.compile(
    r"\b(sorry|admit|native_decide)\b"
    r"|^\s*(axiom|unsafe|implemented_by|extern)\b"
    r"|@\[[^\]]*\b(implemented_by|extern)\b",
    re.MULTILINE,
)

WORKFLOW_SHA_RE = re.compile(r"^\s*-?\s*uses:\s*([^\s#@]+)@([^\s#]+)", re.MULTILINE)
FULL_SHA_RE = re.compile(r"^[0-9a-f]{40}$")

# Lean string prefixes whose {...} holes contain code rather than text.
INTERP_PREFIXES = ("s!", "m!", "f!")


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean 4 comments and string text, keeping code inside interpolations.

    Interpolated strings (`s!"..."`, `m!"..."`, `f!"..."`) carry expressions in
    their `{...}` holes, and those expressions are code. Blanking the whole
    literal let `s!"{sorry}"` hide a `sorry` from FORBIDDEN_LEAN_RE (Issue #70),
    so only the text segments of an interpolated literal are masked here; the
    braces and everything between them are scanned like ordinary source, and
    nested strings, comments and braces inside a hole are handled by the same
    loop.
    """
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0  # block comment nesting
    in_str = False  # inside a string literal
    interp = False  # ...and that literal is interpolated, so {...} is code
    brace = 0  # brace nesting while reading a hole of an interpolated literal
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
            if interp and src[i] == "{":
                in_str = False
                interp = False
                brace = 1
                out.append("{")
                i += 1
            elif src[i] == "\\" and i + 1 < n:
                i += 2
            elif src[i] == '"':
                in_str = False
                i += 1
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if brace > 0 and src[i] == "{":
                brace += 1
                out.append(src[i])
                i += 1
            elif brace > 0 and src[i] == "}":
                brace -= 1
                out.append(src[i])
                i += 1
                if brace == 0:
                    in_str = True
                    interp = True
            elif src[i : i + 2] == "/-":
                depth = 1
                i += 2
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                interp = "".join(out[-2:]) in INTERP_PREFIXES
                out.append('""')
                i += 1
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def is_verified_lean(rel: str) -> bool:
    return rel in VERIFIED_LEAN_FILES or any(rel.startswith(p) for p in VERIFIED_LEAN_PREFIXES)


def main() -> int:
    errors: list[str] = []
    checked = {"files": 0, "lean": 0, "py": 0, "json": 0, "workflows": 0}

    for path in sorted(ROOT.rglob("*")):
        if not path.is_file():
            continue
        rel = path.relative_to(ROOT).as_posix()
        if rel.startswith(".git/"):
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

        # 4. Python syntax check
        if path.suffix == ".py":
            checked["py"] += 1
            try:
                py_compile.compile(str(path), doraise=True)
            except py_compile.PyCompileError as exc:
                errors.append(f"[PYTHON SYNTAX] {rel}: {exc.msg}")

        # 5. JSON validity check
        if path.suffix == ".json":
            checked["json"] += 1
            try:
                json.loads(text)
            except json.JSONDecodeError as exc:
                errors.append(f"[INVALID JSON] {rel}: {exc}")

        # 6. Verified Lean soundness check
        if path.suffix == ".lean" and is_verified_lean(rel):
            checked["lean"] += 1
            cleaned = strip_lean_comments_and_strings(text)
            for m in FORBIDDEN_LEAN_RE.finditer(cleaned):
                line_no = cleaned.count("\n", 0, m.start()) + 1
                errors.append(f"[LEAN SOUNDNESS] {rel}:{line_no} contains forbidden token: {m.group(0).strip()!r}")

        # 7. GitHub Actions workflow hardening check
        if rel.startswith(".github/workflows/") and path.suffix in {".yml", ".yaml"}:
            checked["workflows"] += 1
            if "pull_request_" + "target" in text:
                errors.append(f"[WORKFLOW SECURITY] {rel} uses dangerous pull_request_target trigger")
            for m in WORKFLOW_SHA_RE.finditer(text):
                action_ref, ref_ver = m.group(1), m.group(2)
                if not action_ref.startswith("./") and not FULL_SHA_RE.match(ref_ver):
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
