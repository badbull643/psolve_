"""The learned controller may request evidence but cannot certify candidates."""
from pathlib import Path
import json
import tempfile
import unittest

from harness.feedback import learner as L, problems as G
from harness.feedback.trial import summarize


class Feedback(unittest.TestCase):
    def test_first_violation_and_complete_success(self):
        lab = L.invention.Lab.__new__(L.invention.Lab)
        lab.m = L.Meter(100)
        def failed():
            yield 0, 1, {'wrong': 0}
            raise AssertionError('read past first failure')
        failures = []
        self.assertEqual(lab.feedback(failures, 2, failed()), {'wrong': 0})
        self.assertEqual(failures, [0])
        lab.batch_size = lambda *args: 2
        self.assertEqual(lab.feedback(failures, 2, iter([(0, 1, {'wrong': 0}), (1, 2, {'wrong': 1})])),
                         {'wrong': 0})
        self.assertEqual(failures, [0, 1])
        self.assertIsNone(lab.feedback(failures, 2, iter([])))
        lab.batch_size = lambda *args: 0
        with self.assertRaises(ValueError):
            lab.feedback([], 1, failed())

    def test_budget_and_rollback(self):
        samples = G.source(11)
        self.assertEqual(L.run(samples[0], 'cases', cap=10), dict(status='budget', work=10))
        record, log = L.learn(samples, samples, limit=100)
        self.assertEqual(log['status'], 'budget')
        self.assertEqual(log['work'], 100)
        self.assertEqual(record['program'], L.PARENT)
        # An empty validation set cannot support a strict improvement.
        record, _ = L.learn(samples[:1], [], constants_only=True)
        self.assertEqual(record['program'], L.PARENT)

    def test_allow_list_and_lineage(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/'state.json'
            code = ['add', 'known', 1]
            path.write_text(json.dumps(L.record(code, 'known')))
            self.assertEqual(L.load(path), code)
            for row in (L.record(code, 'cases'), L.record(True, 1), L.record('answer', 1),
                        dict(L.record(code, 'known'), id='changed')):
                path.write_text(json.dumps(row))
                with self.assertRaises(ValueError):
                    L.load(path)

    def test_all_methods_use_fresh_fits(self):
        for kind, degree, mission in list(G.mixed(16))[:8]:
            expected = G.grade(kind, degree, mission)
            for program in (1, 'cases', ['sub', 'attempt', 1]):
                row = L.run(mission, program)
                self.assertEqual(row['value'], expected)
                self.assertGreater(row['fitting'], 0)
                self.assertEqual(bool(row['decisions']), program != 1)
                for d in row['decisions']:
                    self.assertTrue(1 <= d['size'] <= d['cases'])

    def test_grade_and_ledger(self):
        case = next(G.mixed(9))
        arms = dict(frozen=dict(status='answered', value=False, work=10, fitting=1, candidates=2),
                    editable=dict(status='budget', work=12))
        result = summarize([case]*2, [arms]*2, dict(frozen=0, editable=9))['mixed']
        self.assertEqual(result['frozen']['wrong'], 2)
        self.assertEqual(result['editable']['budget'], 2)
        self.assertEqual(result['editable']['total'], 33)
