"""Self-application, admission and persistence through the V1 interface."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest

import v1
import adaptive
import evolution as E
import invention
import rewriter as R
from harness.v1.generations import jobs
from harness.v1.recursive import audit


class SearchPrograms(unittest.TestCase):
    def test_language_and_self_application(self):
        meter = E.Meter(100000)
        code = R.compile_tree(R.Arena(meter), R.SEED)
        self.assertEqual(R.syntax(code), R.SEED)
        successors = R.successors(R.SEED, meter)
        self.assertIn(['merge', ['prune'], ['swap']], successors)
        self.assertNotIn(R.SEED, successors)
        self.assertLessEqual(len(successors), R.WIDTH)
        for form in successors:
            R.validate(form)
            edits = list(R.proposals(form, meter, adaptive.GOALS[0], dict(equations=2, feedback=3)))
            for edit in edits:
                adaptive.validate(edit)
        self.assertGreater(meter.count['edit_dispatch'], 0)
        with self.assertRaises(E.Exhausted):
            R.successors(R.SEED, E.Meter(1))

    def test_invalid_program_cannot_be_loaded(self):
        for bad in [[], ['eval'], ['merge', ['swap']], ['swap', ['grow']], [False],
                    ['odd', ['odd', ['odd', ['odd', ['even', ['prune']]]]]]]:
            machine = dict(E.initial(), program=bad, id=invention.digest(bad))
            state = dict(v1.continual.initial(), improver=machine)
            with self.assertRaises(ValueError):
                v1.decode(*v1.encode(state))
        for code in [True, 42, 'reference', ['sub', 'cases', ['add', 1, ['add', 1, 2]]]]:
            with self.assertRaises(ValueError):
                adaptive.validate(dict(goal=adaptive.GOALS[0], site='feedback', code=code))

    def test_strict_gain_at_equal_or_better_fit(self):
        parent = dict(proposals=[1, 2], score=100, fit=5)
        child = dict(parent, proposals=[1], score=99)
        self.assertTrue(E.improvement(parent, child))
        for bad in (None, dict(child, score=100), dict(child, fit=6),
                    dict(child, proposals=[2, 1])):
            self.assertFalse(E.improvement(parent, bad))


class RecursiveWorker(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name)/'session.db'
        self.path = self.db.with_suffix('.json')
        self.jobs = list(jobs())

    def run_job(self, i, mode='recursive', cap=1000000, wrong=False):
        job = self.jobs[i]
        self.path.write_text(json.dumps(job['mission']))
        with v1.Session(self.db) as s:
            row = s.process(self.path, 1000000, record=str(i), mode=mode, remaining=32,
                            research=cap, reference=-12345 if wrong else job['reference'])
            self.assertEqual(row['paid'], row['solve']+row['research']['work'])
            self.assertLessEqual(row['research']['work'], cap)
            return row

    def test_two_replacements_and_later_use_across_restarts(self):
        rows = [self.run_job(i) for i in range(10)]
        with v1.Session(self.db) as s:
            trace = audit(dict(rows=rows, status=s.status()))
            self.assertEqual(trace['sources'], [0, 1, 1, 2])
            self.assertEqual(len(trace['forms']), 3)
            self.assertEqual(s.status()['paid'], sum(r['paid'] for r in rows))
            self.assertNotIn('reference', json.dumps(s.read()[1]['improver']))
        rows[5]['research']['source'] = rows[1]['research']['source']
        with v1.Session(self.db) as s, self.assertRaisesRegex(ValueError, 'wrong active generator'):
            audit(dict(rows=rows, status=s.status()))

    def test_undo_and_replay(self):
        self.run_job(0)
        adopted = self.run_job(1)['research']['adopted_program']
        with v1.Session(self.db) as s:
            self.assertEqual(s.status()['inventory']['improver'], adopted)
            self.assertEqual(s.rollback()['inventory']['improver']['generation'], 0)
            self.assertFalse(s.status()['can_rollback'])
        self.assertEqual(self.run_job(1)['research']['adopted_program'], adopted)

    def test_failed_check_bad_operation_and_cap(self):
        self.assertTrue(self.run_job(0, wrong=True)['rejected'])
        with v1.Session(self.db) as s:
            self.assertIsNone(s.status()['inventory']['improver'])
        self.run_job(0)
        with v1.Session(self.db) as s:
            machine = s.read()[1]['improver']
            goal, sample = next(iter(machine['samples'].items()))
            episode = E.Episode(dict(sample, operation='incorrect'), goal, None, E.Meter(1000000))
            self.assertIsNone(episode.learn(R.SEED))
        first = self.run_job(1, cap=50000)['research']
        self.assertEqual((first['work'], first['decision']), (50000, 'budget'))
        self.assertEqual(sum(first['ledger'].values()), first['work'])
        with v1.Session(self.db) as s:
            self.assertEqual(s.status()['inventory']['improver']['generation'], 0)
            self.assertFalse(s.read()[1]['policies'])

    def test_fixed_control_proposes_ordinary_edits_only(self):
        self.run_job(0, 'fixed-search')
        study = self.run_job(1, 'fixed-search')['research']
        self.assertTrue(study['practice']['proposals'])
        self.assertEqual(study['program'], R.SEED)
        self.assertNotIn('successors', study)
        with v1.Session(self.db) as s:
            self.assertIsNone(s.status()['inventory']['improver'])
