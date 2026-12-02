#!/usr/bin/env python3
"""The guard must not count or create the bytecode it used to leave behind.

py_compile writes a .pyc next to every checked module, so a local run created
__pycache__ trees that the next run then walked: the "scanned N files" line
depended on whether the guard had been run before, and .pyc files were
pointlessly secret-scanned.

Run from the repository root:
  python -m unittest discover -s tests -p test_main_guard_pycache.py -v
"""
from __future__ import annotations

import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
GUARD = REPO_ROOT / ".github" / "scripts" / "main_guard.py"


def run_guard(root: Path) -> subprocess.CompletedProcess:
    return subprocess.run(
        [sys.executable, str(root / ".github" / "scripts" / "main_guard.py")],
        cwd=str(root),
        capture_output=True,
        text=True,
    )


def scanned_count(proc: subprocess.CompletedProcess) -> int:
    """Parse the "main-guard scanned N files" line."""
    for line in proc.stdout.splitlines():
        if line.startswith("main-guard scanned "):
            return int(line.split()[2])
    raise AssertionError("no scan summary in output:\n" + proc.stdout + proc.stderr)


class PycacheTest(unittest.TestCase):
    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.root = Path(self._tmp.name)
        (self.root / ".github" / "scripts").mkdir(parents=True)
        shutil.copy2(GUARD, self.root / ".github" / "scripts" / "main_guard.py")

    def _add_lean(self, name: str, body: str) -> None:
        d = self.root / "lean" / "GoldbachCircleToolkit"
        d.mkdir(parents=True, exist_ok=True)
        (d / name).write_text(body, encoding="utf-8", newline="\n")

    def test_pycache_contents_are_not_counted(self) -> None:
        self._add_lean("Ok.lean", "theorem ok : True := trivial\n")
        clean = scanned_count(run_guard(self.root))

        cache = self.root / ".github" / "scripts" / "__pycache__"
        cache.mkdir(parents=True, exist_ok=True)
        (cache / "main_guard.cpython-312.pyc").write_bytes(b"\x00not really" * 10)
        polluted = scanned_count(run_guard(self.root))

        self.assertEqual(
            polluted,
            clean,
            "__pycache__ contents changed the scanned file count (%d -> %d)" % (clean, polluted),
        )

    def test_guard_writes_no_pyc(self) -> None:
        self._add_lean("Ok.lean", "theorem ok : True := trivial\n")
        before = sorted(p for p in self.root.rglob("*.pyc"))
        proc = run_guard(self.root)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        after = sorted(p for p in self.root.rglob("*.pyc"))
        self.assertEqual(
            [p.relative_to(self.root).as_posix() for p in after],
            [p.relative_to(self.root).as_posix() for p in before],
            "the guard created bytecode while checking Python files",
        )

    def test_force_added_lean_under_pycache_is_still_scanned(self) -> None:
        # A path-component match on "__pycache__" alone would let this through;
        # the skip must cover bytecode only.
        self._add_lean("Ok.lean", "theorem ok : True := trivial\n")
        evil_dir = self.root / "lean" / "GoldbachCircleToolkit" / "__pycache__"
        evil_dir.mkdir(parents=True)
        (evil_dir / "Evil.lean").write_text("theorem bad : False := sorry\n", encoding="utf-8", newline="\n")
        proc = run_guard(self.root)
        self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
        self.assertIn("LEAN SOUNDNESS", proc.stderr)
        self.assertIn("__pycache__/Evil.lean", proc.stderr)

    def test_force_added_secret_under_pycache_is_still_scanned(self) -> None:
        self._add_lean("Ok.lean", "theorem ok : True := trivial\n")
        cache = self.root / "__pycache__"
        cache.mkdir()
        # Assembled at runtime so this test file does not trip the guard itself.
        header = "-----BEGIN " + "RSA PRIVATE KEY-----\n"
        (cache / "id_rsa").write_text(header, encoding="utf-8", newline="\n")
        proc = run_guard(self.root)
        self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
        self.assertIn("FORBIDDEN FILE", proc.stderr)

    def test_invalid_utf8_is_rejected_like_py_compile(self) -> None:
        # Decoding with errors="replace" turns the byte into U+FFFD, which compile()
        # happily accepts; py_compile rejects the same file. Compiling the raw bytes
        # keeps the two in step. The bad byte has to sit in a string literal: both
        # py_compile and compile() tolerate invalid UTF-8 inside comments.
        self._add_lean("Ok.lean", "theorem ok : True := trivial\n")
        (self.root / "scripts").mkdir()
        (self.root / "scripts" / "bad.py").write_bytes(b"s = '\xff'\n")
        proc = run_guard(self.root)
        self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
        self.assertIn("[PYTHON SYNTAX]", proc.stderr)

    def test_syntax_errors_are_still_reported(self) -> None:

        self._add_lean("Ok.lean", "theorem ok : True := trivial\n")
        (self.root / "scripts").mkdir()
        (self.root / "scripts" / "broken.py").write_text("def f(:\n", encoding="utf-8", newline="\n")
        proc = run_guard(self.root)
        self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
        self.assertIn("[PYTHON SYNTAX]", proc.stderr)
        self.assertIn("scripts/broken.py", proc.stderr)


if __name__ == "__main__":
    unittest.main()
