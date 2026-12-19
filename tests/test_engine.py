"""Smoke and regression tests for the merged engine (CP70 + CP84 modules)."""
import json, os, subprocess, sys, tempfile, unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ENGINE = ROOT / 'engine'
STEP1 = ROOT / 'harness' / 'step1'
ENV = dict(os.environ, PYTHONPATH=str(ENGINE), PYTHONHASHSEED='0')


class Engine(unittest.TestCase):
    def test_all_modules_import(self):
        mods = sorted(p.stem for p in (ENGINE / 'psolve').glob('*.py') if p.stem != '__init__')
        code = 'import importlib\nfor m in %r: importlib.import_module("psolve."+m)' % mods
        r = subprocess.run([sys.executable, '-c', code], env=ENV, capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stderr[-2000:])
        self.assertEqual(len(mods), 102)

    def test_cp70_demo_certifies_with_replayed_proof(self):
        r = subprocess.run([sys.executable, 'run_cp70.py'], cwd=ENGINE, env=ENV,
                           capture_output=True, text=True, timeout=300)
        self.assertEqual(r.returncode, 0, r.stderr[-2000:])
        res = json.loads(r.stdout)
        self.assertEqual(res['status'], 'certified')
        self.assertTrue(res['proof_replayed'])


class FreshSequences(unittest.TestCase):
    """CP84's learner on the 12 step 1 Part B sequences. Recorded result: 9/12."""
    def test_at_least_nine_of_twelve(self):
        reqs = json.loads((STEP1 / 'partb_requests.json').read_text())
        hidden = json.loads((STEP1 / 'partb_hidden.json').read_text())
        seqs = [r['prefix'] for r in reqs if r['kind'] == 'sequence']
        want = [h['target']['next'] for h in hidden if h['family'] == 'sequence']
        with tempfile.TemporaryDirectory() as td:
            inp, out = Path(td) / 'in.json', Path(td) / 'out.json'
            inp.write_text(json.dumps(seqs))
            env = dict(ENV, PYTHONPATH=f"{ENGINE}{os.pathsep}{ROOT / 'tests' / 'cp84'}")
            r = subprocess.run([sys.executable, str(ROOT / 'tests' / 'cp84' / 'cp84_run.py'), '--input', str(inp),
                                '--out', str(out)], cwd=td, env=env, capture_output=True, text=True, timeout=600)
            self.assertEqual(r.returncode, 0, r.stderr[-2000:])
            sys.path.insert(0, str(ENGINE))
            from psolve.b_streams import Streams, O, U, run
            s = Streams.load(json.loads(out.read_text()))
            ok = 0
            for i, target in enumerate(want):
                if i in s.models:
                    meter = U.Meter(10**8); arena = O.Arena(meter)
                    ok += list(run(arena, meter, arena.unpack(s.models[i]), 17))[12:17] == target
            self.assertGreaterEqual(ok, 9)


if __name__ == '__main__':
    unittest.main()
