"""Missing distinctions, protected reuse, both counters and the normal entry point."""
from copy import deepcopy
from pathlib import Path
import json
import tempfile
import unittest

from harness.observations import trial as T
from harness.framework import trial as source
import interfaces
import mask_programs
import observations as O
import observe_search as search
from own_cases import Unsupported
from psolve.universal_discovery import Meter, Exhausted
import solve


class Observations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.trained = T.train(T.PRACTICE, 'guided', True)
        cls.rule = cls.trained['rule']

    def test_single_problem_intervention(self):
        self.assertIsNone(T.train(T.PRACTICE, 'guided')['rule'])
        self.assertIsNone(T.train(T.PRACTICE, 'scalar', True)['rule'])
        self.assertIsNone(T.train(T.PRACTICE, 'unfiltered', True)['rule'])
        log = self.trained['search']
        T.check_probe(T.PRACTICE, log)
        self.assertNotEqual(*log['resolved'])
        self.assertGreater(log['screened'], 0)
        bad = deepcopy(log)
        bad['witness'][0]['keep'] = bad['witness'][1]['keep']
        with self.assertRaises(ValueError):
            T.check_probe(T.PRACTICE, bad)
        self.assertIsNone(search.discover(Meter(T.CAP), (2, [(0, 1)]))[0])

    def test_unrestricted_same_grammar(self):
        other = T.train(T.PRACTICE, 'plain', True)
        self.assertEqual(other['rule'], self.rule)
        self.assertLess(self.trained['search']['comparisons'], other['search']['comparisons'])
        self.assertEqual(T.stress(self.rule), 'exact')
        self.assertEqual(len(set(O.features())), 143)
        self.assertEqual(len(set(O.comparisons())), 18)

    def test_load_and_revalidate(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'rule.json'
            path.write_text(json.dumps(self.rule))
            self.assertEqual(O.load(path), self.rule)
            bad = deepcopy(self.rule)
            bad['decision'][0] = 'eq'
            path.write_text(json.dumps(bad))
            with self.assertRaises(ValueError):
                O.load(path)
            with self.assertRaises(ValueError):
                O.validate(O.record(('member', 'last', 'maximum', 'maximum'), self.rule['decision']))
        # A well-formed alternative with a valid digest still fails if unsafe.
        unsafe = O.record(('all', '', 'count', ''), ('lt', 'step', 'observed'))
        self.assertEqual(O.plan(Meter(T.CAP), 2, [(0, 1)], unsafe, {}), [(0,), ()])
        with self.assertRaises(Unsupported):
            O.plan(Meter(T.CAP), 3, [(0, 2)], unsafe, {})
        with self.assertRaises(Unsupported):
            T.quotient(next(T.targets(25))[1], O.record(self.rule['feature'], ('lt', 'observed', 'position')))

    def test_compatible_with_empty_and_unary_scopes(self):
        self.assertEqual(O.plan(Meter(T.CAP), 0, [], self.rule, {}), [])
        scopes = [(), (0,), (0, 3), (0, 3), (2,)]
        self.assertEqual(O.plan(Meter(T.CAP), 4, scopes, self.rule, {}), [(0,), (0,), (0,), ()])
        with self.assertRaises(ValueError):
            O.plan(Meter(T.CAP), 1, [(1,)], self.rule, {})

    def test_fold_orders(self):
        for f in ('maps', 'words', 'sets', 'colours'):
            case = f, 7, [(0, 2), (2, 3), (0, 5), (1, 3)]
            task = T.task(source.mission(*case), Meter(T.CAP))
            for order in ('forward', 'reverse', 'connected'):
                r = interfaces.evaluate(task, T.CAP, order, observation=self.rule)
                self.assertEqual(r['value'], source.reference(*case))
                self.assertNotIn('last_read', r['trace'])
                self.assertEqual(r['trace']['observation']['id'], self.rule['id'])

    def test_meter(self):
        with self.assertRaises(Exhausted):
            search.discover(Meter(50), (6, T.PRACTICE[0]))
        m = Meter(150)
        with self.assertRaises(Exhausted):
            O.plan(m, 6, T.PRACTICE[0], self.rule, {})
        self.assertEqual(m.paid, sum(m.count.values()))

    def test_saved_program_through_both_routes(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'task.json'
            case = ('words', 6, T.PRACTICE[0])
            path.write_text(json.dumps(source.mission(*case)))
            r = solve.run(path, T.CAP, reference=source.reference(*case), max_submissions=1,
                          observation=self.rule)
            self.assertEqual(r['status'], 'solved')
            trace = r['routes'][0]['evidence']['attempts'][0]['trace']
            self.assertEqual(trace['observation']['id'], self.rule['id'])
        mission = T.ROOT/'harness/invention/missions/16.json'
        reference = T.target_reference('necklace', None)
        r = solve.run(mission, T.CAP, reference=reference, max_submissions=1,
                      memory=mask_programs.memory(), observation=self.rule)
        self.assertEqual((r['status'], r['boundary']['submissions']), ('solved', 1))
        qs = r['routes'][0]['evidence']['details']['quotients']
        self.assertTrue(qs)
        self.assertTrue(all(q['observation']['id'] == self.rule['id'] for q in qs.values()))
