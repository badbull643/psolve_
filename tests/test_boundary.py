"""Tests for the fixed boundary: experiment service, checker, submission limit, meter, log and isolation."""
import json
import os
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / 'harness' / 'step1'))

from boundary.convert import load                                   # noqa: E402
from boundary.session import Session, verify_log, EXPERIMENT_OVERHEAD  # noqa: E402
from boundary.client import Boundary                                 # noqa: E402
import answers as REF                                                # noqa: E402

ENC = ROOT / 'harness' / 'step1' / 'enc_v188'
ANSWERS = json.loads((ROOT / 'harness' / 'step1' / 'answers.json').read_text())


def mission(pid):
    return load(ENC / f'{pid}.json')


class Experiments(unittest.TestCase):
    def test_small_instances_match_independent_reference(self):
        s = Session(mission('A01'), budget=10**7)
        for n in range(4, 11):
            self.assertEqual(s.experiment({'n': n}), dict(status='done', value=REF.a01(n)))
        s = Session(mission('A16'), budget=10**7)
        for n in range(3, 9):
            self.assertEqual(s.experiment({'n': n})['value'], REF.a16(n))

    def test_cost_is_deterministic(self):
        costs = []
        for _ in range(2):
            s = Session(mission('A04'), budget=10**7)
            s.experiment({'c': 31})
            costs.append(s.meter.paid)
        self.assertEqual(costs[0], costs[1])
        self.assertGreater(costs[0], EXPERIMENT_OVERHEAD)

    def test_only_smaller_constants(self):
        s = Session(mission('A01'), budget=10**6)
        for bad in ({'n': 40}, {'n': 41}, {'n': 10, 'gap': 3}, {'size': 3}, {'n': 4.0}, {}):
            self.assertEqual(s.experiment(bad)['status'], 'refused', bad)
        self.assertEqual(s.meter.paid, 0)

    def test_max_work_caps_the_charge(self):
        s = Session(mission('A01'), budget=10**6)
        r = s.experiment({'gap': 1}, max_work=5000)          # 2^40 subsets: hopeless
        self.assertEqual(r['status'], 'too_costly')
        self.assertEqual(s.meter.paid, EXPERIMENT_OVERHEAD + 5000)

    def test_experiments_switched_off_are_refused_at_no_cost(self):
        s = Session(mission('A01'), budget=10**6, experiments=False)
        r = s.experiment({'n': 5})
        self.assertEqual(r['status'], 'refused')
        self.assertIn('off', r['reason'])
        self.assertEqual(s.meter.paid, 0)
        self.assertFalse(s.status()['experiments'])

    def test_budget_is_never_exceeded(self):
        s = Session(mission('A01'), budget=3000)
        s.experiment({'n': 10})                                # needs about 4,000 units
        s.experiment({'n': 9})
        self.assertLessEqual(s.meter.paid, 3000)
        self.assertEqual(s.experiment({'n': 5})['status'], 'too_costly')


class Checker(unittest.TestCase):
    def test_all_step1_problems_with_hidden_reference(self):
        for pid, ans in ANSWERS.items():
            s = Session(mission(pid), budget=1, reference=ans)
            self.assertEqual(s.submit(ans + 1), dict(status='fail'), pid)
            self.assertEqual(s.submit(ans), dict(status='pass'), pid)

    def test_reply_is_pass_or_fail_only_and_submissions_are_limited(self):
        s = Session(mission('A05'), budget=1, reference=4320, max_submissions=2)
        self.assertEqual(s.submit(1), dict(status='fail'))
        self.assertEqual(s.submit(2), dict(status='fail'))
        self.assertEqual(s.submit(4320)['status'], 'refused')

    def test_fallback_evaluation_when_feasible(self):
        s = Session(mission('A05'), budget=1)
        self.assertEqual(s.submit(4320), dict(status='pass'))

    def test_undecidable_without_reference_is_not_counted(self):
        s = Session(mission('A11'), budget=1)                  # maximum over unbounded integers
        self.assertEqual(s.submit(890), dict(status='undecided'))
        self.assertEqual(s.submissions, 0)


class Log(unittest.TestCase):
    def test_hash_chain_and_tamper_detection(self):
        s = Session(mission('A01'), budget=10**6, reference=ANSWERS['A01'])
        s.experiment({'n': 6}); s.experiment({'n': 99}); s.submit(5)
        self.assertTrue(verify_log(s.log))
        s.log[1]['reply']['status'] = 'done'
        self.assertFalse(verify_log(s.log))


class Isolation(unittest.TestCase):
    def test_engine_never_imports_the_boundary(self):
        import ast
        for p in (ROOT / 'engine').rglob('*.py'):
            for n in ast.walk(ast.parse(p.read_text())):
                names = [a.name for a in n.names] if isinstance(n, ast.Import) else \
                        [n.module or ''] if isinstance(n, ast.ImportFrom) else []
                for name in names:
                    self.assertFalse(name.split('.')[0] == 'boundary', p)

    def test_evaluator_not_importable_from_engine_path(self):
        code = 'import psolve.evaluate'                        # V114 evaluator module name
        r = subprocess.run([sys.executable, '-c', code], env=dict(os.environ, PYTHONPATH=str(ROOT / 'engine')),
                           capture_output=True, text=True)
        self.assertNotEqual(r.returncode, 0)

    def test_client_holds_no_answer_or_evaluator_and_mirrors_charges(self):
        sys.path.insert(0, str(ROOT / 'engine'))
        from psolve.residual_unified import Meter
        import time
        m = Meter(10**6, time.monotonic() + 600)
        with Boundary(ENC / 'A01.json', budget=10**6, meter=m, reference=ANSWERS['A01']) as b:
            self.assertEqual(set(vars(b)), {'_p', '_meter'})
            r = b.experiment({'n': 8})
            self.assertEqual(r['value'], REF.a01(8))
            self.assertEqual(m.paid, r['cost'])
            self.assertEqual(b.submit(ANSWERS['A01'])['status'], 'pass')


if __name__ == '__main__':
    unittest.main()
