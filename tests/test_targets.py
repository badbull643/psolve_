"""Target choice, cache validity, rollback and isolation from grading."""
from collections import Counter
from pathlib import Path
import json
import tempfile
import unittest

from harness.targets import search as S, trial as T
from invent_sum import fit


class Targets(unittest.TestCase):
    def test_profile_matches_original_and_unrelated_rule_stays_idle(self):
        for kind, degree, mission in T.sample(71, 'balanced', 0):
            original = S.L.run(mission, 1)
            profiled = S.run(mission)
            profile = profiled.pop('profile')
            self.assertEqual(original, profiled)
            self.assertGreater(profile['equations'], 0)
            self.assertGreater(profile.get('feedback', 0), 0)
            other = S.run(mission, dict(goal='other', site='feedback', code='cases'))
            self.assertEqual(other['value'], T.G.grade(kind, degree, mission))
            self.assertEqual(other['work'], original['work']+1)
            self.assertFalse(other['decisions'])

    def test_incremental_fit_requires_identical_prefix(self):
        mission = T.G.source(71)[0]
        m = S.L.Meter(S.L.CAP)
        lab = S.Targeted(S.L.task(mission, m), m, None, Counter())
        lab.events.append(dict(tested=1))
        lab.reuse = lab.const(1)
        for width, rows, reused in [
            (2, [([1, 0], 3)], 0),
            (2, [([1, 0], 3), ([0, 1], 2)], 1),
            (2, [([1, 0], 4), ([0, 1], 2)], 0),
            (2, [([1, 0], 4)], 0),
            (1, [([1], 4)], 0),
            (1, [([1], 4), ([1], 5)], 1),
            (1, [([1], 4)], 0),
        ]:
            before = lab.profile['reused_rows']
            self.assertEqual(lab.fit(rows, width), fit(S.L.Meter(S.L.CAP), rows, width))
            self.assertEqual(lab.profile['reused_rows']-before, reused)

    def test_target_follows_work_and_validation_can_reject(self):
        def example(goal, phase, cost):
            return dict(goal=goal, phase=phase, cost=cost)

        def runner(m, edit, cap):
            goal = m['goal']
            cost = m['cost']
            if edit:
                cost += -20 if m['phase'] == 'fit' else 20
            return dict(status='answered', goal=goal, work=cost, value=1,
                        profile=dict(equations=cost//2, feedback=cost//3))

        for a, b in (('first', 'second'), ('second', 'first')):
            practice = [example(a, 'fit', 500), example(b, 'fit', 90)]
            result, log = S.learn(practice, [example(a, 'validate', 300)], runner=runner)
            self.assertEqual({g for g, _ in log['slots']}, {a})
            self.assertEqual(log['decision'], 'rollback')
            self.assertEqual(result, S.state())
        self.assertFalse(S.improves([dict(status='answered', work=3, value=2)],
                                    [dict(status='answered', work=1, value=3)]))

    def test_budget_and_policy_validation(self):
        result, log = S.learn(T.G.source(2), [], limit=8)
        self.assertEqual(result, S.state())
        self.assertEqual(log['decision'], 'budget')
        self.assertEqual(log['work'], 8)
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/'state.json'
            edit = dict(goal='run debit', site='equations', code=1)
            path.write_text(json.dumps(S.state(edit)))
            self.assertEqual(S.load(path), edit)
            for bad in (dict(edit, goal='*'), dict(edit, code=True), dict(edit, code='answer')):
                path.write_text(json.dumps(S.state(bad)))
                with self.assertRaises(ValueError):
                    S.load(path)
            path.write_text(json.dumps(dict(S.state(edit), id='bad')))
            with self.assertRaises(ValueError):
                S.load(path)

    def test_disjoint_batches_and_equal_pair_charges(self):
        practice = [m for _, _, m in T.sample(1, 'counting', 'practice')]
        blocked = {S.L.invention.digest(m) for m in practice}
        self.assertTrue(all(S.L.invention.digest(m) not in blocked
                            for _, _, m in T.sample(1, 'counting', 0, blocked)))
        examples = T.G.source(1)[:1]
        policy, log = S.learn(examples, examples)
        replay = S.learn(examples, examples, selected=list(reversed(log['slots'])))
        self.assertEqual((policy, log), replay)
