"""The engine's own small-case counter (strict arm): correct on small instances, honest about what it can't do,
deterministic, and built from metered single steps."""
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / 'engine'))
sys.path.insert(0, str(ROOT / 'harness' / 'step1'))
sys.path.insert(0, str(ROOT / 'tasks'))
import own_cases as OC          # noqa: E402
import answers as R             # noqa: E402
import generator as G           # noqa: E402

ENC = ROOT / 'harness' / 'step1' / 'enc_v188'


def mission(pid):
    return json.loads((ENC / f'{pid}.json').read_text())


class Counter(unittest.TestCase):
    def test_small_step1_instances(self):
        cases = [('A01', {'n': 10, 'gap': 2}, R.a01(10)), ('A02', {'n': 6}, R.a02(6)), ('A03', {'n': 4}, R.a03(4)),
                 ('A04', {'c': 41}, 40), ('A05', {'N': 2024}, 4320), ('A07', {'n': 10}, R.a07(10)),
                 ('A08', {'k': 6}, 12), ('A10', {'n': 9, 'k': 3}, 35), ('A12', {'N': 20, 'm': 5}, 8),
                 ('A13', {'n': 4}, 10), ('A14', {'n': 5, 'k': 3}, 30), ('A16', {'n': 8, 'm': 3}, R.a16(8))]
        for pid, params, ref in cases:
            r = OC.evaluate(mission(pid), params, 5_000_000)
            self.assertEqual((r['status'], r.get('value')), ('done', ref), pid)

    def test_generated_small_instances_of_every_family(self):
        import random
        small = dict(subsets=lambda g: G.subsets_task(g, n=g.randint(5, 9)),
                     strings=lambda g: G.strings_task(g, n=g.randint(4, 7)),
                     arithmetic=lambda g: G.arithmetic_task(g, N=g.randint(30, 200)),
                     permutations=lambda g: G.permutations_task(g, n=g.randint(4, 6)))
        rng = random.Random(4242)
        for fam, make in small.items():
            for _ in range(8):
                m, ref, _ = make(rng)
                r = OC.evaluate(m, m['parameters'], 20_000_000)
                self.assertEqual((r['status'], r.get('value')), ('done', ref), (fam, m))

    def test_refuses_what_it_cannot_do_exactly(self):
        r = OC.evaluate(mission('A11'), {'c': 100, 'e': 10}, 10**6)      # maximum over unbounded integers
        self.assertEqual(r['status'], 'unsupported')
        r = OC.evaluate(mission('A09'), {'s': 7, 'm': 4}, 10**6)          # tuples of unbounded integers
        self.assertEqual(r['status'], 'unsupported')
        self.assertLess(r['work'], 10**4)

    def test_budget_and_determinism(self):
        a = OC.evaluate(mission('A01'), {'n': 12, 'gap': 2}, 10**7)
        b = OC.evaluate(mission('A01'), {'n': 12, 'gap': 2}, 10**7)
        self.assertEqual(a, b)
        c = OC.evaluate(mission('A01'), {'n': 12, 'gap': 2}, a['work'] // 2)
        self.assertEqual(c, dict(status='too_costly', work=a['work'] // 2))

    def test_program_is_b_data_and_steps_are_elementary(self):
        from psolve import base_engine as B, base_objects as O, universal_discovery as U
        m = U.Meter(10**6)
        a = O.Arena(m)
        q = B.mission_task(a, mission('A16'))
        prog = OC.plan(a, B.freeze_params(a, q.args[0], {'n': 6, 'm': 3}))
        self.assertEqual(prog.op, 'prog/fold')
        self.assertEqual(prog.args[2].op, 'prog/enumerate')
        OC.Run(m).value(prog, {})
        self.assertGreater(m.count['elementary_step'], 0)
        self.assertGreater(m.count['problem_op'], 0)


class Grow(unittest.TestCase):
    def test_grow_gives_the_same_answers_as_full_enumeration(self):
        import random
        from psolve import base_engine as B, base_objects as O, universal_discovery as U
        small = dict(subsets=lambda g: G.subsets_task(g, n=g.randint(5, 9)),
                     strings=lambda g: G.strings_task(g, n=g.randint(4, 8)),
                     permutations=lambda g: G.permutations_task(g, n=g.randint(4, 6)),
                     arithmetic=lambda g: G.arithmetic_task(g, N=g.randint(30, 150)))
        rng = random.Random(7)
        for fam, make in small.items():
            for _ in range(8):
                m, ref, _ = make(rng)
                for mode in ('enumerate', 'grow'):
                    meter = U.Meter(5 * 10 ** 7)
                    a = O.Arena(meter)
                    q = B.mission_task(a, m)
                    t = B.freeze_params(a, q.args[0], m['parameters'])
                    self.assertEqual(OC.Run(meter, enumeration=mode).value(OC.plan(a, t), {}), ref, (fam, mode, m))

    def test_grow_prunes_where_the_condition_can_be_checked_early(self):
        import state as S
        st = S.load().derive('grow', 'test', {}, add={'oc_enumeration': ('grow', ())})
        plain = OC.evaluate(mission('A01'), {'n': 12, 'gap': 2}, 10 ** 8, S.load())
        grown = OC.evaluate(mission('A01'), {'n': 12, 'gap': 2}, 10 ** 8, st)
        self.assertEqual(plain['value'], grown['value'])
        self.assertLess(grown['work'], plain['work'] // 2)


if __name__ == '__main__':
    unittest.main()
