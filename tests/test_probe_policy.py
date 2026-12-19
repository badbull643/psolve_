"""Regression checks for the policy, its controls, and a portable learner."""
from itertools import islice
import json
from pathlib import Path
import tempfile
import unittest

from harness.probing import controller as C
from harness.probing import trial as T
from harness.probing.apply import learn_observation
from harness.observations.refine import follow_up, neighbours
from harness.observations.trial import source

ROWS = ((3, 4), (0, 5), (1, 5), (2, 5))


class ProbePolicy(unittest.TestCase):
    def test_original_control_and_isolation(self):
        e = C.Episode(6, ROWS)
        parent = dict(rule=e.rule, work=e.initial, search=e.log)
        fixed = follow_up(ROWS, parent, 'challenge')
        for policy in (C.FIXED, C.NEVER, C.RIVALS, C.policy(1, 'span', 1, 'full')):
            single = C.Episode(6, ROWS).apply(policy)
            self.assertEqual(single, e.apply(policy))
        self.assertEqual(fixed['work'], e.apply(C.FIXED)['work'])
        self.assertEqual(fixed['rule'], e.apply(C.FIXED)['rule'])
        self.assertEqual(e.apply(C.NEVER)['probes'], 0)
        self.assertEqual(e.apply(C.FIXED)['refit'], True)
        self.assertNotEqual(e.apply(C.FIXED)['rule'], e.rule)
        self.assertEqual(e.initial, e.apply(C.NEVER)['work'])

    def test_edit_prefix(self):
        e = C.Episode(6, ROWS)
        previous = e.previous
        old = list(islice(neighbours(C.Meter(C.CAP), ROWS, previous), C.WIDTH))
        prefix = list(C.mutations(C.Meter(C.CAP), 6, ROWS, previous, 'prefix'))
        full = list(C.mutations(C.Meter(C.CAP), 6, ROWS, previous, 'full'))
        self.assertEqual(old, [x[0] for x in prefix])
        self.assertEqual(prefix, full[:C.WIDTH])
        self.assertNotIn(previous, [x[0] for x in full])

    def test_rival_must_agree_during_practice(self):
        e = C.Episode(6, ROWS)
        m = C.Meter(C.CAP)
        cases = [ROWS, e.previous]
        opponents = C.rivals(m, e.rule, 6, cases)
        self.assertTrue(opponents)
        for other in opponents:
            self.assertNotEqual(other, e.rule)
            for rows in cases:
                self.assertEqual(C.decisions(m, e.rule, 6, rows), C.decisions(m, other, 6, rows))

    def test_surrogate_cost_equals_standalone_replay(self):
        problem = (6, ROWS)
        gates, results, spent = T.table(problem)
        self.assertGreater(spent, C.Episode(*problem).initial)
        for i, gate in enumerate(C.gates()):
            enabled, cost = gates[i]
            rank, limit, scope = list(C.actions())[i]
            replay = C.Episode(*problem).apply(C.policy(gate, rank, limit, scope))
            r = results[i+1] if enabled else results[0]
            self.assertEqual(replay, dict(r, work=r['work']+cost))

    def test_round_trip_and_reject_untrusted_policy(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'controller.json'
            p = C.policy(['ne','outer','inner'], 'new', 4, 'full')
            path.write_text(json.dumps(C.saveable(p)))
            loaded = C.load(path)
            self.assertEqual(loaded, p)
            mission = source.mission('words', 6, ROWS)
            rule, log = learn_observation(mission, loaded)
            self.assertTrue(log['probes'])
            C.O.validate(rule)
            for bad in (dict(p, limit=99), dict(p, gate='grade'), dict(p, rank='answer')):
                path.write_text(json.dumps(C.saveable(bad)))
                with self.assertRaises(ValueError):
                    C.load(path)
            path.write_text(json.dumps(dict(C.saveable(p), id='changed')))
            with self.assertRaises(ValueError):
                C.load(path)

    def test_separate_sizes(self):
        fit = {n for n, _ in T.practice(15)}
        validation = {n for n, _ in T.practice(15, True)}
        test = {n for _, (n, _) in T.measurement(15)}
        self.assertTrue(fit.isdisjoint(validation))
        self.assertTrue(test.isdisjoint(fit | validation))
