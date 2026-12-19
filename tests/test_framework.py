"""The audit must fail closed, including on a bad transferred program."""
import unittest

from harness.framework.trial import MODES, PRACTICE, mission, reference, run
from harness.framework.partitions import predict
from harness.framework.projection import forms
from harness.representations.draw import practice


class Framework(unittest.TestCase):
    def test_collision_across_problems(self):
        # At step 1, position 0 occurs once in both. The read at position
        # 1 is complete in A, while B still needs the read at position 2.
        self.assertEqual(len(set(forms(False))), 19)
        self.assertEqual(len(set(forms(True))), 55)
        for edge, required in [((0, 1), False), ((0, 2), True)]:
            self.assertEqual((1, 0, edge.count(0)), (1, 0, 1))
            case = ('words', 3, [edge])
            r = run(mission(*case), 'transfer', ('exists', 'lt', 'step', 'j'))
            self.assertEqual(r['value'], reference(*case))
            self.assertEqual(r['retained'], 1 + int(required))
        self.assertEqual(run(mission(*PRACTICE), 'hidden')['status'], 'refused')
        safe = run(mission(*PRACTICE), 'safe')
        rel = run(mission(*PRACTICE), 'relations')
        self.assertEqual(safe['value'], reference(*PRACTICE))
        self.assertEqual(rel['value'], safe['value'])
        self.assertLess(rel['retained'], safe['retained'])

    def test_transfer_checks_every_read(self):
        problem = mission(*PRACTICE)
        for rule in [None, ['lt', 'step', 'step'], ['lt', 'step', 'last'],
                     ['exists', 'lt', 'step', 'unknown']]:
            self.assertEqual(run(problem, 'transfer', rule)['status'], 'refused')
        with self.assertRaises(ValueError):
            run(problem, 'unknown')

    def test_against_enumeration(self):
        prior = run(mission(*PRACTICE), 'relations')['rule']
        for family in ('words', 'sets', 'maps', 'colours'):
            edges = [(0, 2), (1, 2), (1, 5), (2, 4)]
            if family == 'maps':
                edges.append((0, 1, 5))
            case = (family, 7, edges)
            expected = reference(*case)
            for order in ('forward', 'reverse', 'connected'):
                for mode in MODES:
                    with self.subTest(family=family, order=order, mode=mode):
                        r = run(mission(*case), mode, prior, order=order)
                        if mode == 'hidden' and r['status'] == 'refused':
                            continue
                        self.assertEqual(r['value'], expected)

    def test_join_access_versus_selection(self):
        case = practice()
        single = predict(case, 'single')
        active = predict(case, 'all')
        search = predict(case, 'search')
        self.assertEqual(single['status'], 'refused')
        self.assertEqual(single['rows'], active['rows'])
        self.assertEqual(active['rows'], search['rows'])
        self.assertEqual(active['answer'], search['answer'])
        self.assertIsInstance(active['answer'], int)
        self.assertGreater(search['joins'], 0)
        self.assertEqual(active['joins'], 0)

    def test_search_exhaustion(self):
        r = run(mission(*PRACTICE), 'relations', cap=1000)
        self.assertEqual((r['status'], r['work'], r['value']), ('budget', 1000, None))
