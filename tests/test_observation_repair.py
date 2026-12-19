"""Checks for the post-hoc challenge policy, separate from the original trial."""
from copy import deepcopy
import unittest

from harness.observations.refine import CAP, O, Meter, Unsupported, follow_up, stress, train


class ObservationRepair(unittest.TestCase):
    def test_unsafe_first_fit_is_challenged(self):
        rows = ((3, 4), (0, 5), (1, 5), (2, 5))
        first = train([rows], 'guided', True)
        saved = deepcopy(first)
        result = follow_up(rows, first, 'challenge')
        self.assertEqual(first, saved)
        self.assertTrue(result['log']['refit'])
        self.assertGreater(result['work'], first['work'])
        example = result['log']['probe']
        self.assertEqual(sum(a != b for a, b in zip(rows, example)), 1)
        with self.assertRaises(Unsupported):
            O.plan(Meter(CAP), 6, example, first['rule'], {})
        for case in (rows, first['search']['changed'], example):
            O.plan(Meter(CAP), 6, case, result['rule'], {})
        self.assertEqual(stress(result['rule']), 'exact')

    def test_reuse_without_refit(self):
        rows = ((0, 1), (1, 3), (2, 4), (3, 5))
        first = train([rows], 'guided', True)
        r = follow_up(rows, first, 'challenge', limit=2)
        self.assertEqual(r['rule'], first['rule'])
        self.assertEqual(r['log'], {'refit': False, 'probes': 2})
        self.assertTrue(follow_up(rows, first, 'extra')['log']['refit'])
        self.assertEqual(follow_up(rows, first, 'initial')['work'], first['work'])
        first['work'] = CAP
        failed = follow_up(rows, first, 'challenge')
        self.assertIsNone(failed['rule'])
        self.assertEqual(failed['work'], CAP)
