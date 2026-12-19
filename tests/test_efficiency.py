"""Local evidence, safety, and paired accounting on small examples."""
import unittest
from unittest.mock import patch

from harness.efficiency.repair import C, Efficient, Unsupported, unused
from harness.efficiency import trial as E


class Efficiency(unittest.TestCase):
    def test_pending_reads(self):
        m = C.Meter(C.CAP)
        scopes = ((0, 2), (), (2,), (2, 3))
        schedule = [(0,), (0,), (2,), ()]
        self.assertIsNone(unused(m, schedule, scopes))
        for k, p in [(1, 1), (2, 0), (3, 2)]:
            changed = schedule.copy()
            changed[k] += (p,)
            self.assertEqual(unused(m, changed, scopes), dict(cut=k, position=p))
        with self.assertRaises(C.Exhausted):
            unused(C.Meter(1), schedule, scopes)

    def test_replaces_only_for_strict_savings(self):
        policy = C.policy(['ne', 'outer', 'inner'], 'old', 4, 'full')
        rows = ((4, 6), (2, 5))
        parent = C.Episode(7, rows).apply(policy)
        self.assertFalse(parent['refit'])
        e = Efficient(7, rows)
        result = e.attempt(policy)
        self.assertTrue(result['replaced'])
        evidence = result['evidence']
        self.assertEqual(evidence['reason'], 'excess')
        self.assertLess(evidence['replacement'], evidence['stored'])
        changed = next(k for k, v in e.evidence.items() if v is evidence)
        k, p = (evidence['witness'][x] for x in ('cut', 'position'))
        self.assertFalse(any(p in row and max(row) > k for row in changed))
        self.assertIn(p, C.O.plan(C.Meter(C.CAP), 7, changed, parent['rule'], {})[k])
        with patch.object(C.Episode, 'refit', return_value=parent['rule']):
            self.assertFalse(Efficient(7, rows).attempt(policy)['replaced'])
        with self.assertRaises(ValueError):
            e.attempt(policy)

    def test_unsafe_still_refits(self):
        rows = ((3, 4), (0, 5), (1, 5), (2, 5))
        e = Efficient(6, rows)
        r = e.attempt(C.FIXED)
        self.assertEqual(r['evidence'], dict(reason='unsafe'))
        self.assertEqual(C.Episode(6, rows).apply(C.FIXED)['rule'], r['rule'])
        changed = next(k for k, v in e.evidence.items() if v['reason'] == 'unsafe')
        with self.assertRaises(Unsupported):
            C.O.plan(C.Meter(C.CAP), 6, changed, e.rule, {})
        C.O.plan(C.Meter(C.CAP), 6, changed, r['rule'], {})

    def test_no_silent_fallback_and_no_duplicate_training_charge(self):
        fit = dict(rule=None, work=23)
        records = [('example', (), dict(previous=fit, repair=fit))]*2
        ans = dict(status='answered', value=3, work=11)
        with patch.object(E, 'fold', return_value=ans) as fold, patch.object(E, 'quotient', return_value=ans):
            rows = E.transfer(records, [dict(fold={}, quotient={})])
            fold.assert_called_once_with({}, None)
        grade = E.score(records, rows, [dict(fold=3, quotient=4)], 100)
        self.assertEqual(grade['costs']['repair']['total'], 146)
        self.assertEqual(grade['costs']['direct']['total'], 44)
        self.assertEqual(grade['counts']['quotient']['direct']['wrong'], 2)
        self.assertEqual(grade['counts']['fold']['repair']['no_rule'], 2)
        self.assertEqual(grade['common_solver_work']['answers'], 0)
