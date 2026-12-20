#!/usr/bin/env python3
"""Regression tests for the release's ordered `#print axioms` records.

Run `python3 -B test_audit.py` next to check_all.py, or pass `--bundle DIR`
for a separate, trusted release directory. Only the Python standard library
and the release sources are needed. The logs are synthetic: these tests do
not run Lean, replay objects, or establish the provenance of a real log.
"""

import argparse
from collections import Counter
from importlib import import_module
from pathlib import Path
import sys
import unittest


FULL = ['propext', 'Classical.choice', 'Quot.sound']
EXTRA = 'Example.extraAxiom'
MISMATCH = 'wrong number, order, name or axiom list: '
HERE = Path(__file__).resolve().parent


def load_checker(bundle):
    """Import the actual checker without leaving bytecode in the release."""
    path = (bundle / 'check_all.py').resolve(strict=True)
    old_path = sys.path[:]
    old_flag = sys.dont_write_bytecode
    try:
        sys.dont_write_bytecode = True
        sys.path.insert(0, str(bundle))
        checker = import_module('check_all')
        if Path(checker.__file__).resolve() != path or checker.v.BASE != path.parent:
            raise RuntimeError('checker or verify module loaded from another bundle')
        return checker
    finally:
        sys.path[:] = old_path
        sys.dont_write_bytecode = old_flag


def render(rows):
    """Produce Lean-style text independently of the parser's regular expression."""
    return ''.join(f"'{name}' depends on axioms: [{', '.join(axioms)}]\n"
                   for name, axioms in rows)


class AuditTests(unittest.TestCase):
    bundle = HERE

    @classmethod
    def setUpClass(cls):
        cls.checker = load_checker(cls.bundle)
        # Validate the release lock, sources and ordered audit commands first.
        cls.groups = cls.checker.inputs()['audits']
        if not cls.groups or not all(cls.groups.values()):
            raise RuntimeError('expected nonempty release audit groups')
        cls.counts = Counter()

    def accept(self, case, expected, text):
        with self.subTest(case=case):
            self.assertEqual(self.checker.check_rows(text, expected), expected)
            self.counts['accepted'] += 1

    def reject(self, case, expected, text, reason=MISMATCH):
        with self.subTest(case=case):
            with self.assertRaises(RuntimeError) as caught:
                self.checker.check_rows(text, expected)
            message = str(caught.exception)
            if reason == MISMATCH:
                self.assertTrue(message.startswith(reason), message)
            else:
                self.assertEqual(message, reason)
            self.counts[case[0]] += 1

    def test_release_groups(self):
        # A theorem may legitimately occur in more than one audit group.
        for group, rows in self.groups.items():
            self.accept(group, rows, render(rows))

    def test_row_identity(self):
        for group, rows in self.groups.items():
            for i, (name, axioms) in enumerate(rows):
                before, after = rows[:i], rows[i + 1:]
                self.reject(('missing', group, name), rows, render(before + after))
                self.reject(('duplicate', group, name), rows,
                            render(before + [rows[i]] + rows[i:]))
                self.reject(('renamed', group, name), rows,
                            render(before + [[name + '_other', axioms]] + after))
                if i and rows[i - 1] != rows[i]:
                    self.reject(('duplicate_at_same_count', group, name), rows,
                                render(before + [rows[i - 1]] + after))
                    self.reject(('swapped_rows', group, name), rows,
                                render(before[:-1] + [rows[i], rows[i - 1]] + after))

    def test_exact_axiom_lists(self):
        for group, rows in self.groups.items():
            for i, (name, axioms) in enumerate(rows):
                changes = {'extra_axiom': axioms + [EXTRA],
                           'duplicate_axiom': axioms + [axioms[0]]}
                if len(axioms) > 1:
                    changes['reversed_axioms'] = axioms[::-1]
                    changes['strict_subset'] = axioms[:-1]
                if set(axioms) < set(FULL):
                    changes['allowed_superset'] = FULL
                for kind, other in changes.items():
                    changed = rows[:i] + [[name, other]] + rows[i + 1:]
                    self.reject((kind, group, name), rows, render(changed))

    def test_synthetic_subsets(self):
        # Both directions use only permitted axioms. Swapping the lists even
        # preserves the aggregate multiplicity of every axiom and every name.
        small = ['propext', 'Quot.sound']
        rows = [['Example.first', FULL], ['Example.second', small]]
        self.accept('mixed subsets', rows, 'Example.first : True\n' + render(rows))
        for kind, left, right in [('strict_subset', small, small),
                                  ('allowed_superset', FULL, FULL),
                                  ('swapped_lists', small, FULL),
                                  ('same_size_subset', FULL, FULL[:2])]:
            self.reject((kind, 'synthetic'), rows,
                        render([['Example.first', left], ['Example.second', right]]))

    def test_independent_axiom_allowlist(self):
        # A deliberately non-release expectation isolates the allowlist check:
        # a mismatch against a real release row would fail earlier.
        rows = [['Example.outside', FULL + [EXTRA]]]
        self.reject(('outside_allowlist',), rows, render(rows), 'unexpected axiom')

    def test_unparsed_records(self):
        rows = [['Example.first', FULL]]
        for line in ["'Example.extra' depends on axioms: [propext",
                     "'Example.extra' does not depend on any axioms"]:
            self.reject(('unparsed', line), rows, render(rows) + line + '\n', 'unparsed row')

    def test_diagnostics(self):
        rows = [['Example.first', FULL]]
        for token in ['sorryAx', 'sorry', 'admit', 'panic', 'error:', 'warning:']:
            self.reject(('diagnostic', token), rows, render(rows) + token + '\n',
                        'diagnostic in output')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bundle', type=Path, default=HERE,
                        help='directory containing check_all.py (default: next to this file)')
    args = parser.parse_args()
    AuditTests.bundle = args.bundle.resolve(strict=True)
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(AuditTests)
    result = unittest.TextTestRunner(stream=sys.stdout, verbosity=2).run(suite)
    if not result.wasSuccessful():
        return 1
    groups = AuditTests.groups
    names = [name for rows in groups.values() for name, _ in rows]
    counts = AuditTests.counts
    total = sum(counts.values())
    print('Release SHA-256:', AuditTests.checker.LOCK)
    print(f'{len(groups)} groups, {len(names)} rows, {len(set(names))} distinct names')
    print('Cases:', ', '.join(f'{key}={counts[key]}' for key in sorted(counts)))
    print(f"PASS: {total} synthetic logs; {counts['accepted']} accepted, "
          f"{total - counts['accepted']} rejected as expected")
    return 0


if __name__ == '__main__':
    sys.exit(main())
