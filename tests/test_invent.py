"""Definitions invented from failed proofs, and the checker's rules for the moves they need."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))
from genesis import defs as D, induct as I, invent as V      # noqa: E402
from boundary import induction as K                         # noqa: E402

_LIB = {}
x, y, n, m = D.v('x'), D.v('y'), D.v('n'), D.v('m')


def library():
    if not _LIB:
        th = D.Theory()
        p = I.Prover(th, step_limit=20_000)
        I.explore(p)
        _LIB['lib'] = (th, list(p.lemmas), list(p.certs), set(p.inactive))
    return _LIB['lib']


def inventor(invent=True):
    th, lemmas, certs, inactive = library()
    p = V.Inventor(th.copy(), lemmas, invent=invent, step_limit=20_000, max_work=300_000)
    p.certs, p.inactive = list(certs), set(inactive)
    return p


def check(p, goal, cert):
    return K.check(p.th.signature(), p.th.definitions(), p.library(), (goal, cert))


class Invention(unittest.TestCase):
    def test_parity_sum_needs_an_invented_property(self):
        text = 'total(x, integers(0, n - 1), x % 2)'
        for invent in (False, True):
            p0 = inventor(invent)
            term, th, ps = D.translate(text, p0.th)
            p = p0.child(th)
            goal = (term, ('quot', n, D.num(2)))
            c = p.prove(*goal)
            if not invent:
                self.assertIsNone(c)
                continue
            self.assertIsNotNone(c)
            self.assertTrue(check(p, goal, c)[0])
            names = [nm for nm in p.th.order if V.invented(nm)]
            self.assertEqual(len(names), 1)
            # whatever form it took, it is "less than 2" on small values
            self.assertEqual(V.table(p.th, names[0]), {i: i < 2 for i in range(6)})

    def test_false_statement_invents_nothing(self):
        p0 = inventor()
        l, r, th, _ = D.translate_statement('(n % 3) * (n % 3) == n % 3', p0.th)
        p = p0.child(th)
        before = list(p.th.order)
        self.assertIsNone(p.prove(l, r))
        self.assertEqual(p.th.order, before)
        self.assertEqual(p.record['kept'], [])

    def test_rejected_candidates_are_rolled_back(self):
        p = inventor()
        th = p.th
        n_lemmas, order = len(p.lemmas), list(th.order)
        obs = dict(u=('mod', n, D.num(2)), g='g0', lg=D.Z, rg=D.S(D.Z), hg=(), pos=[(0, (0,))], neg=[(1, (0,))],
                   uvars=['n'])
        spec = (None, [(('@', D.Z), D.F), (('@', D.S(x)), D.F)], lambda t: ('@', t), None)
        self.assertIsNone(p.try_predicate(spec, D.Z, D.S(D.Z), (), obs))
        self.assertEqual(th.order, order)
        self.assertEqual(len(p.lemmas), n_lemmas)
        self.assertTrue(p.record['rejected'])

    def test_boolean_goal_is_left_to_the_other_moves(self):
        p0 = inventor()
        l, r, th, _ = D.translate_statement('(n % 2 == 3) == False', p0.th)
        p = p0.child(th)
        c = p.prove(l, r)
        self.assertIsNotNone(c)
        self.assertTrue(check(p, (l, r), c)[0])

    def test_capture(self):
        u = ('mod', n, D.num(2))
        self.assertTrue(V.captures(u, ('mul', u, u), u, ()))
        self.assertFalse(V.captures(u, ('add', u, n), u, ()))


class CheckerRules(unittest.TestCase):
    def setUp(self):
        self.th = D.Theory()
        self.sig, self.defs = self.th.signature(), self.th.definitions()

    def run_check(self, goal, cert, lemmas=()):
        return K.check(self.sig, self.defs, list(lemmas), (goal, cert))

    def test_natcases_and_absurd(self):
        # eqn(x, S(x)) = false: cases on x; the successor case still needs induction, so check the zero case shape
        goal = (('eqn', D.Z, D.S(D.Z)), D.F)
        self.assertTrue(self.run_check(goal, ('join', [(('def', 'eqn', 1), 'lr', ())], []))[0])
        # a branch with hypothesis Z = S(Z) closes by absurd; one without such a hypothesis does not
        cert = ('cases', ('eqn', D.Z, D.S(D.Z)), ('hypnorm', 0, [(('def', 'eqn', 1), 'lr', ())], [], ('absurd', 0)),
                ('join', [], []))
        self.assertFalse(self.run_check((x, y), cert)[0])          # the false branch has nothing to close it
        self.assertIn('not contradictory', self.run_check((x, y), ('absurd', 0))[1])
        # natcases needs a fresh predecessor
        bad = ('natcases', 'x', 'x', ('join', [], []), ('join', [], []))
        self.assertIn('fresh', self.run_check((x, x), bad)[1])

    def test_eqhyp_needs_eqn_true(self):
        goal = (x, y)
        cert = ('cases', ('eqn', x, y), ('eqhyp', 1, ('join', [], [])), ('join', [], []))
        self.assertIn('not an eqn', self.run_check(goal, cert)[1])

    def test_inst_needs_an_earlier_lemma(self):
        self.assertIn('not available', self.run_check((x, x), ('inst', 0, {}, ('join', [], [])))[1])


if __name__ == '__main__':
    unittest.main()
