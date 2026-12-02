#!/usr/bin/env python3
"""Pin the two invariants of research_handoff/tools that nothing else covers.

The numeric experiment scripts under research_handoff/tools/ are now covered by
per-script importability tests (tests/test_*_importable.py) and by the
pointwise-engine contract test (tests/test_pointwise_engine.py). Two things are
still unpinned, and both are copy-paste hazards rather than per-script ones:

1. log_lam4 and spec_val are pasted verbatim into several of these scripts. They
   agree today; the next edit to one copy must not land while the others stay
   behind. The test hashes each definition and requires a single digest.

2. test_k6_zero_diag_re.py consumes the third component returned by
   solve_pointwise. Issue #44 was exactly this mismatch: the caller wrote
   r0[2][k] and compared the result to a float, which raised
   "TypeError: '>' not supported between instances of 'tuple' and 'float'".
   The producer side is pinned by test_pointwise_engine.py; this pins the
   consumer side so the two cannot drift apart again in either direction.

Neither test needs numpy or scipy: the scripts are parsed, never executed, so
these run in any environment and cannot be skipped by a missing wheel.

Run from the repository root:
  python -m unittest discover -s tests -p test_tools_shared_helpers.py -v
"""
from __future__ import annotations

import ast
import hashlib
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
TOOLS_DIR = REPO_ROOT / "research_handoff" / "tools"


def parse(path: Path) -> ast.Module:
    """Parse one script, naming the file when it does not parse."""
    return ast.parse(path.read_text(encoding="utf-8"), filename=str(path))


class SharedHelperDrift(unittest.TestCase):
    """Helpers that are byte-identical across the numeric scripts must stay so.

    log_lam4 and spec_val are copy-pasted into several of these scripts. They are
    currently the same text everywhere; the point of this test is that the next
    edit to one copy cannot land without either updating all of them or making
    the divergence a deliberate, reviewable change.

    build_lhs_row and sample_4d_body are deliberately NOT listed: their bodies
    differ per script because each one assembles a different monomial basis.
    """

    SHARED = ("log_lam4", "spec_val")

    def test_shared_helpers_have_not_drifted(self):
        digests = {}
        for path in sorted(TOOLS_DIR.glob("*.py")):
            src = path.read_text(encoding="utf-8")
            for node in ast.walk(parse(path)):
                if not isinstance(node, ast.FunctionDef) or node.name not in self.SHARED:
                    continue
                segment = ast.get_source_segment(src, node) or ""
                digest = hashlib.sha256(segment.encode("utf-8")).hexdigest()
                digests.setdefault(node.name, {}).setdefault(path.name, set()).add(digest)

        for name in self.SHARED:
            copies = digests.get(name, {})
            self.assertGreaterEqual(
                len(copies),
                2,
                "expected at least two copies of %s under research_handoff/tools" % name,
            )
            distinct = {digest for found in copies.values() for digest in found}
            self.assertEqual(
                len(distinct),
                1,
                "%s has drifted between copies: %s"
                % (name, sorted(copies)),
            )


class CallerSideShape(unittest.TestCase):
    """test_k6_zero_diag_re.py must consume the active list, not index into it.

    Issue #44 was this exact mismatch: the caller wrote r0[2][k] and compared the
    result to 1e-4, raising
    "TypeError: '>' not supported between instances of 'tuple' and 'float'".
    The producer side is pinned by test_pointwise_engine.py; this one pins the
    consumer side so the two cannot drift apart again in either direction.
    """

    CALLER = TOOLS_DIR / "test_k6_zero_diag_re.py"

    def test_does_not_index_the_active_list(self):
        if not self.CALLER.exists():
            self.skipTest("test_k6_zero_diag_re.py not present")
        tree = parse(self.CALLER)
        offenders = []
        for node in ast.walk(tree):
            if not isinstance(node, ast.Subscript):
                continue
            inner = node.value
            if not isinstance(inner, ast.Subscript):
                continue
            if not isinstance(inner.value, ast.Name) or inner.value.id not in {"r0", "r1"}:
                continue
            if isinstance(inner.slice, ast.Constant) and inner.slice.value == 2:
                offenders.append(node.lineno)
        self.assertEqual(
            offenders,
            [],
            "test_k6_zero_diag_re.py subscripts the active list (r0[2][...] / r1[2][...]) "
            "at line(s) %s; iterate over r0[2] directly instead (Issue #44)" % offenders,
        )


if __name__ == "__main__":
    unittest.main()
