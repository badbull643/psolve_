"""Cross-check algorithms, the replay boundary and the learned B controller."""
import json
from pathlib import Path
import random
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import solve
import entry
import interfaces
import portfolio as P
import reflection as R
import translations
from tasks import generator as G


def task(mission):
    a = entry.O.Arena(entry.U.Meter(1000000))
    q = entry.B.mission_task(a, mission)
    return entry.B.freeze_params(a, q.args[0], a.value(q.args[1]))


class Integrated(unittest.TestCase):
    def test_three_orders_against_generator(self):
        rng = random.Random(173)
        for family in ('subsets', 'permutations', 'strings'):
            for _ in range(16):
                problem, answer, _ = G.MAKERS[family](rng, n=rng.randint(4, 8))
                for order in ('forward', 'reverse', 'connected'):
                    out = interfaces.evaluate(task(problem), 1000000, order)
                    self.assertEqual(out.get('value'), answer, (problem, order, out))

    def test_projections_rechecked(self):
        m = G.mission('count(s, sequences(integers(0, 1), 8), forall(i, integers(0, 6), s[i] != s[i+1]))', {})
        t = task(m)
        r = interfaces.evaluate(t, 100000, 'forward', True, [['lt', 'step', 'step']])
        self.assertEqual(r['value'], 2)
        self.assertGreater(r['trace']['counterexamples'], 0)
        self.assertFalse(r['trace']['reused'])
        r2 = interfaces.evaluate(t, 100000, 'forward', True, [r['trace']['projection']])
        self.assertTrue(r2['trace']['reused'])
        self.assertEqual(r2['value'], 2)
        self.assertEqual(interfaces.evaluate(t, 14, 'forward')['status'], 'too_costly')

    def test_additive_and_mapping(self):
        for source, answer in [
                ('maximum(S, subsets(integers(1, 7)), card(S), forall(a, S, not member(a+1,S)))', 4),
                ('minimum(S, subsets(integers(1, 7), 3), total(a,S,a), True)', 6),
                ('count(S, subsets(integers(1, 6), 2), True)', 15),
                ('count(f, functions(integers(1, 4), integers(1, 2)), f[1] == f[4])', 8),
                ('count(f, colourings(integers(1, 3), 3), f[1] != f[2])', 18)]:
            self.assertEqual(interfaces.evaluate(task(G.mission(source, {})), 100000, 'forward')['value'], answer)

    def test_unsupported_indirection_and_nonperiodic(self):
        t = task(G.mission('count(p, permutations(integers(0, 5)), p[p[0]] == 2)', {}))
        self.assertEqual(interfaces.evaluate(t, 100000, 'forward')['status'], 'unsupported')
        t = task(G.mission('total(x, integers(1, 1000), x*x)', {}))
        self.assertEqual(translations.evaluate(t, 100000, 2)['status'], 'unsupported')

    def test_translations(self):
        rng = random.Random(211)
        for _ in range(48):
            m, answer, _ = G.arithmetic_task(rng, N=3000)
            r = translations.evaluate(task(m), 100000, 2)
            self.assertEqual(r.get('value'), answer, (m, r))
        t = task(G.mission('total(x, integers(1, 32351), x % 47)', {}))
        self.assertEqual(translations.evaluate(t, 100000, 2)['value'], sum(x % 47 for x in range(1, 32352)))

    def test_budget_boundary_and_rollback(self):
        st = P.seed(True)
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / 'state.json'
            st.save(path)
            loaded = P.S.load(path)
            self.assertEqual(st.digest, loaded.digest)
            for cap in (900, 1000000):
                r = solve.run(ROOT / 'harness/step1/enc_v188/A01.json', cap, 313679521, state=loaded)
                self.assertLessEqual(r['paid'], cap)
                self.assertEqual(r['boundary']['paid'], 0)
            self.assertEqual((r['status'], r['evidence_kind']), ('solved', 'computed'))
            self.assertEqual(r['boundary']['submissions'], 1)
            self.assertEqual(P.S.load(path).digest, st.digest)
            self.assertEqual(P.seed().value('agenda'), [])
        with self.assertRaises(P.S.InvalidState):
            P.validate(['when', '*', '*', ['limit', 20, ['exec', 'input']]])

    def test_controller_rewrites_and_counterfactual(self):
        st = P.seed()
        ds = [dict(gain=1, saving=1000, errors=0), dict(gain=3, saving=-500, errors=0)]
        trials = [dict(fit=d, support=1, agenda=[]) for d in ds]
        choices = [R.choose(trials, r, a, entry.U.Meter(10000)) for r, a in R.controllers(st, True)]
        self.assertEqual(choices[0], 0)
        self.assertIn(1, choices)
        self.assertFalse(R.safe(dict(gain=4, saving=800, errors=1)))
        self.assertEqual(R.abstract([('count','a'), ('count','b')]), ['count','*'])

    def test_counterfactual_adoption_and_no_gain(self):
        st = P.seed()
        rows = [dict(signature=['term/count', 'term/dom_sequences'], index=i, status='unsolved',
                     paid=1000, obligation='change construction') for i in range(3)]
        def probe(row, program, quote):
            return dict(status='solved' if program[0] in ('evaluate', 'fold') else 'unsupported', paid=100)
        def replay(child, batch):
            fold = child.value('agenda')[0][3][2][0] == 'fold'
            return [dict(status='solved' if fold or i == 0 else 'unsolved', paid=1500 if fold else 10)
                    for i in range(3)]
        child, log = R.improve(st, [rows, rows], probe, replay)
        self.assertTrue(log['meta_changed'])
        self.assertEqual(child.parent, st.digest)
        self.assertEqual(child.value('agenda')[0][3][2][0], 'fold')
        self.assertNotEqual(P.code(st.entries['propose_score'][0]), P.code(child.entries['propose_score'][0]))
        same, log = R.improve(st, [rows, rows], probe, lambda *args: rows)
        self.assertIs(same, st)
        self.assertIsNone(log['adopted'])


if __name__ == '__main__':
    unittest.main()
