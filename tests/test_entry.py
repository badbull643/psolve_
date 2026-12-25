"""Tests for the single entry point: whole missions go in, routes are chosen by root, answers are checked."""
import json
import sys
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import solve                                    # noqa: E402
import entry                                    # noqa: E402  (solve put engine/ on the path)
import state as S

ENTRY = ROOT / 'harness' / 'entry'
STEP1 = ROOT / 'harness' / 'step1'
ANSWERS = json.loads((STEP1 / 'answers.json').read_text())


class Solving(unittest.TestCase):
    def test_default_combined_and_explicit_policies(self):
        path = STEP1 / 'enc_v188' / 'A01.json'
        expected = S.load(ROOT / 'harness/integrated/results/combined.json')
        report = solve.run(path, 1_000_000, reference=ANSWERS['A01'])
        self.assertEqual(report['state']['digest'], expected.digest)
        self.assertEqual((report['status'], report['solved_by']), ('solved', 'portfolio'))
        args = [sys.executable, str(ROOT / 'solve.py'), str(path), '--budget', '1000000',
                '--reference', str(ANSWERS['A01'])]
        for flags, name in [([], 'combined'), (['--legacy'], 'seed'), (['--integrated'], 'integrated'),
                            (['--state', str(S.SEED_PATH)], 'seed')]:
            with self.subTest(flags=flags):
                row = json.loads(subprocess.check_output(args + flags, cwd=ROOT / 'tests'))
                self.assertEqual(row['state']['name'], name)
                if not flags:
                    self.assertEqual(row['state']['digest'], expected.digest)
                    self.assertEqual(row['answer'], ANSWERS['A01'])

    def test_existential_problems_are_solved_checked_and_replayed(self):
        for pid in ('E1', 'E2'):
            r = solve.run(ENTRY / f'{pid}.json', 300_000, record=pid)
            self.assertEqual(r['status'], 'solved', pid)
            self.assertEqual(r['solved_by'], 'cp70-hypersection')
            route = r['routes'][0]
            self.assertEqual(route['check'], 'pass')
            self.assertTrue(route['evidence']['proof_replayed'])
            self.assertEqual(r['boundary']['submissions'], 1)

    def test_false_claim_is_refuted_with_a_proof_and_budget_holds(self):
        r = solve.run(ENTRY / 'E3.json', 50_000, record='E3')
        self.assertEqual((r['status'], r['answer'], r['evidence_kind']), ('solved', False, 'certified'))
        self.assertEqual(r['boundary']['submissions'], 1)
        self.assertLessEqual(r['paid'], 50_000)
        # The controls have no way to refute it and must still say nothing.
        r = solve.run(ENTRY / 'E3.json', 50_000, record='E3', use_hub=False)
        self.assertEqual((r['status'], r['boundary']['submissions']), ('unsolved', 0))


class WholeProblems(unittest.TestCase):
    def test_every_step1_problem_enters_and_is_never_outside(self):
        for pid, ans in ANSWERS.items():
            r = solve.run(STEP1 / 'enc_v188' / f'{pid}.json', 2_000, reference=ans, record=pid, arm='experiments')
            self.assertIn(r['root'], ('term/count', 'term/total', 'term/minimum', 'term/maximum'), pid)
            self.assertIn(r['status'], ('solved', 'unsolved'), pid)
            self.assertNotIn('outside', json.dumps(r), pid)
            self.assertLessEqual(r['paid'], 2_000, pid)
            self.assertEqual(len(r['task_digest']), 64)


class SmallCases(unittest.TestCase):
    """Regression items: problems the small-cases route has solved must stay solved."""
    def test_solved_items_stay_solved(self):
        for arm, pid in (('experiments', 'A07'), ('experiments', 'A14'), ('strict', 'A07')):
            r = solve.run(STEP1 / 'enc_v188' / f'{pid}.json', 1_000_000, reference=ANSWERS[pid], record=pid, arm=arm,
                          state=S.load())
            self.assertEqual(r['status'], 'solved', (arm, pid))
            self.assertEqual(r['evidence_kind'], 'conjecture')
            self.assertEqual(r['routes'][-1]['evidence']['source'],
                             'experiment service' if arm == 'experiments' else 'own counter')
            self.assertEqual(r['solved_by'], 'small-cases')
            route = r['routes'][-1]
            self.assertEqual(route['check'], 'pass')
            self.assertEqual(route['evidence']['holdout'], 2)
            self.assertLessEqual(r['paid'], 1_000_000)

    def test_strict_arm_never_uses_the_experiment_service(self):
        r = solve.run(STEP1 / 'enc_v188' / 'A16.json', 300_000, reference=ANSWERS['A16'], record='A16', arm='strict')
        self.assertEqual(r['boundary']['paid'], 0)
        self.assertEqual(r['arm'], 'strict')

    def test_no_answer_without_enough_small_cases(self):
        r = solve.run(STEP1 / 'enc_v188' / 'A13.json', 1_000_000, reference=ANSWERS['A13'], record='A13', state=S.load())
        self.assertEqual(r['status'], 'unsolved')
        self.assertEqual(r['boundary']['submissions'], 0)
        self.assertIn('small cases', r['reason'])

    def test_coverage_guard_blocks_small_cases_short_of_other_constants(self):
        # sum of x mod 47 looks like triangular numbers for N <= 12: with the guard it must not be extrapolated
        import tempfile
        guarded = S.load(ROOT / 'engine' / 'state' / 'b9s4_gen0.json')
        m = dict(schema='psolver-v185', kind='evaluate', parameters=dict(N=5000, m=47), term='total(x, integers(1, N), x % m)')
        from genesis import route as derive
        saved = derive.BOOK
        with tempfile.TemporaryDirectory() as td:
            derive.BOOK = Path(td) / 'no-shapes.json'      # the guard is about small cases, not derivation
            try:
                path = Path(td) / 'summod.json'
                path.write_text(json.dumps(m))
                r = solve.run(path, 1_000_000, reference=sum(x % 47 for x in range(1, 5001)), record='summod',
                              state=guarded)
            finally:
                derive.BOOK = saved
        self.assertEqual(r['status'], 'unsolved')
        self.assertEqual(r['boundary']['submissions'], 0)
        self.assertIn('short of the other constants', r['reason'])
        r = solve.run(STEP1 / 'enc_v188' / 'A14.json', 1_000_000, reference=ANSWERS['A14'], record='A14',
                      arm='experiments', state=guarded)
        self.assertEqual(r['status'], 'solved')                 # other constant k = 3 is well covered
        self.assertNotIn('sc_coverage', S.load().entries)       # the seed state doesn't check: old runs reproduce

    def test_degenerate_small_cases_are_not_extrapolated(self):
        # x // 20 summed up to N is 0 for every N below 20: a sequence of zeros must not become an answer
        import tempfile
        m = dict(schema='psolver-v185', kind='evaluate', parameters=dict(N=5000, k=20), term='total(x, integers(1, N), x // k)')
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'floor.json'
            path.write_text(json.dumps(m))
            r = solve.run(path, 1_000_000, reference=sum(x // 20 for x in range(1, 5001)), record='floor', state=S.load())
        self.assertEqual(r['status'], 'unsolved')
        self.assertEqual(r['boundary']['submissions'], 0)
        self.assertIn('nearly all zero', r['reason'])


class FakeBoundary:
    def __init__(self, mission):
        self.mission, self.submitted = mission, []

    def statement(self):
        return self.mission

    def experiment(self, constants, max_work=None):
        raise AssertionError('not used')

    def submit(self, answer):
        self.submitted.append(answer)
        return dict(status='fail')

    def status(self):
        return dict(paid=0, submissions=len(self.submitted), log_digest='-')


class Robustness(unittest.TestCase):
    def test_unreadable_mission_is_unsolved_not_a_crash(self):
        bad = dict(schema='psolver-v185', kind='evaluate', parameters={}, term='count(x, integers(0, 3), y == 1)')
        r = entry.solve(FakeBoundary(bad), 10_000)
        self.assertEqual(r['status'], 'unsolved')
        self.assertIn('could not be read', r['reason'])

    def test_wrong_answer_is_reported_as_wrong(self):  # noqa: D102
        m = json.loads((ENTRY / 'E2.json').read_text())
        fb = FakeBoundary(m)
        r = entry.solve(fb, 300_000)
        self.assertEqual(fb.submitted, [True])
        self.assertEqual(r['status'], 'wrong')

    def test_registry_is_declared_data(self):
        for route in entry.ROUTES:
            self.assertTrue(route['name'] and route['accepts'] and route['origin'] and callable(route['run']))


if __name__ == '__main__':
    unittest.main()
