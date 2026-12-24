"""Genesis on the B nucleus: the wire form, strategies, strengthened induction, and abstraction across inventions."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))
from genesis import defs as D, induct as I, invent as V, abstract as A, bwire as W   # noqa: E402
from boundary import induction as K                                                # noqa: E402

x, y, m, k, n = D.v('x'), D.v('y'), D.v('m'), D.v('k'), D.v('n')
LT = [(('@', D.Z, D.Z), D.F), (('@', D.Z, D.S(y)), D.T), (('@', D.S(x), D.Z), D.F), (('@', D.S(x), D.S(y)), ('@', x, y))]


def lt(th, name='lt'):
    th.define(name, [(V.rename(a, '@', name), V.rename(b, '@', name)) for a, b in LT], 'bool')


class Wire(unittest.TestCase):
    def test_library_round_trip_and_recheck(self):
        th = D.Theory()
        p = I.Prover(th)
        st = (('add', x, y), ('add', y, x))
        c = p.prove(*st)
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/'lib.json'
            W.save(path, th, p.lemmas, p.certs, p.inactive)
            th2, lemmas, certs, inactive = W.load(path)
        self.assertEqual((th2.order, th2.eqs, th2.kinds), (th.order, th.eqs, th.kinds))
        self.assertEqual((lemmas, certs, inactive), (p.lemmas, p.certs, p.inactive))
        a = W.arena()
        self.assertEqual(W.uncert(W.cert(a, c)), c)
        self.assertTrue(K.check(th2.signature(), th2.definitions(), list(zip(lemmas, certs)), (st, c))[0])

    def test_terms_are_interned_b_objects(self):
        a = W.arena()
        t = ('mod', n, D.num(2))
        self.assertIs(W.term(a, t), W.term(a, ('mod', n, D.num(2))))
        self.assertEqual(W.unterm(W.term(a, t)), t)

    def test_strategy_is_data(self):
        a = W.arena()
        moves, limits = W.unstrategy(W.strategy(a, I.DEFAULT_STRATEGY, {'natcase_depth': 3}))
        self.assertEqual(moves, I.DEFAULT_STRATEGY)
        p = I.Prover(D.Theory())
        p.strategy = ('induct',)                    # induction alone still proves add(x, 0) = x
        self.assertIsNotNone(p.prove(('add', x, D.Z), x))
        p.strategy = ()
        self.assertIsNone(p.prove(('add', x, D.Z), x))


class StrongInduction(unittest.TestCase):
    def test_symmetry_of_equality_needs_it(self):
        st = (('eqn', x, y), ('eqn', y, x))
        for strong in (False, True):
            th = D.Theory()
            p = I.Prover(th, natural_cases=True)
            p.strong = strong
            c = p.prove(*st)
            self.assertEqual(c is not None, strong)
            if c:
                self.assertTrue(K.check(th.signature(), th.definitions(), p.library(), (st, c))[0])

    def test_checker_binds_only_quantified_variables(self):
        th = D.Theory()
        ck = K.Checker(th.signature(), th.definitions())
        qh = [(('add', m, x), x, ('x',))]
        # binding x is allowed; m is fixed and must match itself
        self.assertEqual(ck.step(('add', m, D.Z), (('qhyp', 0), 'lr', ()), [], [], qh), D.Z)
        with self.assertRaises(K.Bad):
            ck.step(('add', n, D.Z), (('qhyp', 0), 'lr', ()), [], [], qh)

    def test_checker_rejects_quantifying_a_fixed_variable(self):
        th = D.Theory()
        goal = (('eqn', x, y), ('eqn', y, x))
        cert = ('cases', ('eqn', y, D.Z),
                ('sinduct', 'x', 'm9', {'y': 'y_q'}, ('join', [], []), ('join', [], [])), ('join', [], []))
        ok, why = K.check(th.signature(), th.definitions(), [], (goal, cert))
        self.assertIn('fixed', why)


class Abstraction(unittest.TestCase):
    def theory(self):
        th = D.Theory()
        th.define('p1', [(('p1', D.Z), D.T), (('p1', D.S(x)), ('eqn', x, D.Z))], 'bool')
        th.define('p2', [(('p2', D.Z), D.T), (('p2', D.S(x)), ('p1', x))], 'bool')
        return th

    def test_uses_anti_unify_to_one_numeral(self):
        th = self.theory()
        gs = A.groups([('p1', ('mod', D.v('m1'), D.num(2))), ('p2', ('mod', n, D.num(3)))], th)
        self.assertEqual(len(gs), 1)
        self.assertEqual(gs[0]['members'], {'p1': 2, 'p2': 3})
        fitting = [e for nm, e in A.two_argument_shapes(th) if e and A.fits(th, nm, e, gs[0]['members'])]
        self.assertIn(LT, fitting)                  # x < y, among others that agree at small values

    def test_abstraction_is_proved_and_checked(self):
        th = self.theory()
        p = V.Inventor(th, step_limit=20_000, max_work=600_000)
        p.strong = p.plain = True
        p.uses = [('p1', ('mod', D.v('m1'), D.num(2))), ('p2', ('mod', n, D.num(3)))]
        rec = A.abstract(p)
        self.assertIsNotNone(rec)
        self.assertEqual(V.table(p.th, rec['name']), {(i, j): i < j for i in range(6) for j in range(6)})
        self.assertEqual(len(rec['bridges']), 2)
        self.assertTrue(rec['general'].endswith('= true') and not rec['general'].startswith('not'))
        self.assertIsNone(K.check_lemmas(p.th.signature(), p.th.definitions(), p.library())[1])

    def test_no_abstraction_without_a_shared_spine(self):
        th = self.theory()
        gs = A.groups([('p1', ('mod', n, D.num(2))), ('p2', ('quot', n, D.num(3)))], th)
        self.assertEqual(gs, [])

    def test_general_lemma_for_every_divisor(self):
        th = D.Theory()
        lt(th)
        p = V.Inventor(th, step_limit=20_000, max_work=600_000)
        p.strong = p.plain = True
        st = (('lt', ('mod', m, D.S(k)), D.S(k)), D.T)
        c = p.prove(*st, inductions=3)
        self.assertIsNotNone(c)
        self.assertTrue(K.check(p.th.signature(), p.th.definitions(), p.library(), (st, c))[0])


if __name__ == '__main__':
    unittest.main()
