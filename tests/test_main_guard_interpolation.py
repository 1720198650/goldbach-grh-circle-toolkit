#!/usr/bin/env python3
"""Regression tests for the Lean scanner in .github/scripts/main_guard.py (Issue #70).

Interpolated strings (s!"...", m!"...", f!"...") carry expressions inside their
{...} holes, and those expressions are code. The scanner used to blank the whole
literal, so

    def x : String := s!"{sorry}"

became

    def x : String := s!""

and FORBIDDEN_LEAN_RE never saw the sorry. Only the text segments of an
interpolated literal may be masked; the holes have to stay visible.

Run from the repository root:
  python -m unittest discover -s tests -p test_main_guard_interpolation.py -v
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

sys.path.insert(0, str(GUARD.parent))
import main_guard as mg  # noqa: E402


def forbidden(src: str) -> bool:
    """True when the scanner still exposes a forbidden token in src."""
    return bool(mg.FORBIDDEN_LEAN_RE.search(mg.strip_lean_comments_and_strings(src)))


class InterpolationTest(unittest.TestCase):
    """Code inside {...} of an interpolated string must stay scannable."""

    def test_issue_repro_is_caught(self) -> None:
        self.assertTrue(forbidden('def x : String := s!"{sorry}"' + "\n"))

    def test_all_three_prefixes_are_caught(self) -> None:
        for prefix in ("s!", "m!", "f!"):
            with self.subTest(prefix=prefix):
                self.assertTrue(forbidden('def x : String := %s"{sorry}"' % prefix + "\n"))

    def test_sorry_inside_a_hole_expression_is_caught(self) -> None:
        self.assertTrue(forbidden('def x : String := s!"{ (by exact (by sorry)) }"' + "\n"))

    def test_nested_interpolation_is_caught(self) -> None:
        self.assertTrue(forbidden('def x : String := s!"{ s!"{sorry}" }"' + "\n"))

    def test_trailing_sorry_after_an_interpolated_string_is_caught(self) -> None:
        src = 'def x : String := s!"{n}"' + "\ntheorem bad : False := sorry\n"
        self.assertTrue(forbidden(src))


class NoFalsePositives(unittest.TestCase):
    """Text segments, nested strings and comments must not trip the guard."""

    def test_plain_string_still_masks_its_contents(self) -> None:
        self.assertFalse(forbidden('def s : String := "sorry"' + "\n"))

    def test_interpolated_text_segment_is_masked(self) -> None:
        self.assertFalse(forbidden('def x : String := s!"no sorry here"' + "\n"))

    def test_nested_strings_inside_a_hole_are_masked(self) -> None:
        src = 'def x : String := s!"{ if h then "sorry" else "axiom" }"' + "\n"
        self.assertFalse(forbidden(src))

    def test_closing_brace_inside_a_nested_string_does_not_end_the_hole(self) -> None:
        # The "}" is string text; the hole closes at the final brace only.
        src = 'def x : String := s!"{ "}" }"' + "\nsorry_free : True := trivial\n"
        self.assertFalse(forbidden(src))

    def test_line_comment_inside_a_hole_is_removed(self) -> None:
        self.assertFalse(forbidden('def x : String := s!"{ 1 -- sorry\n }"' + "\n"))

    def test_block_comment_is_still_removed(self) -> None:
        self.assertFalse(forbidden("/- sorry -/\ntheorem t : True := trivial\n"))


class EndToEnd(unittest.TestCase):
    """A repository whose only Lean file smuggles sorry must fail the guard."""

    def _run_guard(self, lean_source: str) -> subprocess.CompletedProcess:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / ".github" / "scripts").mkdir(parents=True)
            shutil.copy2(GUARD, root / ".github" / "scripts" / "main_guard.py")
            lean_dir = root / "lean" / "GoldbachCircleToolkit"
            lean_dir.mkdir(parents=True)
            (lean_dir / "Evil.lean").write_text(lean_source, encoding="utf-8", newline="\n")
            return subprocess.run(
                [sys.executable, str(root / ".github" / "scripts" / "main_guard.py")],
                cwd=str(root),
                capture_output=True,
                text=True,
            )

    def test_interpolated_sorry_fails_the_guard(self) -> None:
        proc = self._run_guard('def x : String := s!"{sorry}"\n')
        self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
        self.assertIn("LEAN SOUNDNESS", proc.stderr)

    def test_clean_interpolation_passes_the_guard(self) -> None:
        proc = self._run_guard('def x (n : Nat) : String := s!"n = {n}"\n')
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)


if __name__ == "__main__":
    unittest.main()
