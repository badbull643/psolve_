"""Ground-up definitions, the induction prover, and the boundary's independent checker."""
import itertools
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/'harness'/'theory'))
sys.path.insert(0, str(ROOT/'harness'/'bench'))
from genesis import defs as D, induct as I, b3        # noqa: E402
from boundary import induction as K                  # noqa: E402

x, y, z, n, a = D.v('x'), D.v('y'), D.v('z'), D.v('n'), D.v('a')
_EXPLORED = {}


def explored():
    if not _EXPLORED:
        th = D.Theory()
        p = I.Prover(th, step_limit=20_000)
        I.explore(p)
        _EXPLORED['p'] = (th, p)
    return _EXPLORED['p']


class Definitions(unittest.TestCase):
    def test_only_constructors_and_definitions(self):
        th = D.Theory()
        for _, l, r in th.equations():
            for t in (l, r):
                for h in K.heads(t):
                    self.assertTrue(h in D.CONSTRUCTORS or h in th.eqs, h)

    def test_fast_reading_matches_the_equations(self):
        th = D.Theory()
        fast = th.evaluator()
        D.SPEED = False
        try:
            slow = D.make_evaluator(th)
            for op in ('add', 'mul', 'pow', 'mod', 'quot'):
                for i, j in itertools.product(range(7), range(5)):
                    t = (op, D.num(i), D.num(j))
                    self.assertEqual(fast(t, {}), slow(t, {}), (op, i, j))
        finally:
            D.SPEED = True

    def test_agree_with_the_mark_programs(self):
        import number_tower as nt
        th = D.Theory()
        for op, prog in (('add', 'add'), ('mul', 'mul'), ('pow', 'pow'), ('mod', 'mod'), ('quot', 'quot')):
            for i, j in itertools.product(range(6), range(1, 4)):
                self.assertEqual(th.value((op, D.num(i), D.num(j)), {}), len(nt.run(prog, nt.nat(i), nt.nat(j))))

    def test_translation(self):
        import derive
        for q in derive.TASKS:
            term, th, ps = D.translate(q)
            for e in derive.envs_for(ps)[:30]:
                self.assertEqual(th.value(term, e), derive.reference(q, e), (q, e))
        with self.assertRaises(ValueError):
            D.translate('total(x, integers(2, n), x)')


class Prover(unittest.TestCase):
    def test_commutativity_from_nothing(self):
        th = D.Theory()
        p = I.Prover(th)
        c = p.prove(('add', x, y), ('add', y, x))
        self.assertIsNotNone(c)                    # needs a lemma it speculates and proves itself
        self.assertGreater(len(p.lemmas), 0)
        ok, why = K.check(th.signature(), th.definitions(), p.library(), ((('add', x, y), ('add', y, x)), c))
        self.assertTrue(ok, why)

    def test_exploration_finds_the_semiring_laws(self):
        th, p = explored()
        ok, why = K.check_lemmas(th.signature(), th.definitions(), p.library())
        self.assertIsNone(why)
        for l, r in [(('mul', y, x), ('mul', x, y)), (('add', ('add', x, y), z), ('add', x, ('add', y, z))),
                     (('mul', x, ('add', y, z)), ('add', ('mul', x, y), ('mul', x, z)))]:
            self.assertTrue(p.joinable(l, r, robust=True), D.show(l))

    def test_count_of_multiples(self):
        th0, p0 = explored()
        term, th, ps = D.translate('count(x, integers(1, N), x % a == 0)', th0)
        p = p0.child(th)
        goal = (term, ('quot', D.v('N'), D.v('a')))
        c = p.prove(*goal)
        self.assertIsNotNone(c)
        self.assertTrue(K.check(th.signature(), th.definitions(), p.library(), (goal, c))[0])
        bad = (term, ('mod', D.v('N'), D.v('a')))
        self.assertIsNone(p.prove(*bad))
        self.assertFalse(K.check(th.signature(), th.definitions(), p.library(), (bad, c))[0])

    def test_closed_form_conjectures(self):
        th0, _ = explored()
        term, th, ps = D.translate('total(x, integers(1, n), x * x)', th0)
        cands = I.closed_forms(th, term, ps)
        self.assertTrue(any(c == 6 and d == 0 for c, d, _, _ in cands))


class Checker(unittest.TestCase):
    def setUp(self):
        self.th = D.Theory()
        self.sig = self.th.signature()
        self.defs = self.th.definitions()

    def test_rejects_nonterminating_definition(self):
        sig = dict(self.sig, f=(('nat',), 'nat'))
        bad = self.defs+[('f', [(('f', D.Z), D.Z), (('f', D.S(x)), ('f', D.S(x)))])]
        n_, why = K.check_lemmas(sig, bad, [])
        self.assertIn('smaller', why)

    def test_rejects_incomplete_and_overlapping(self):
        sig = dict(self.sig, f=(('nat',), 'nat'))
        for eqs in ([(('f', D.Z), D.Z)], [(('f', D.Z), D.Z), (('f', x), D.Z), (('f', D.S(y)), D.Z)]):
            self.assertIn('covered', K.check_lemmas(sig, self.defs+[('f', eqs)], [])[1])

    def test_rejects_changed_equality(self):
        defs = [(nm, eqs if nm != 'eqn' else eqs[:3]+[(eqs[3][0], D.T)]) for nm, eqs in self.defs]
        self.assertIn('standard', K.check_lemmas(self.sig, defs, [])[1])

    def test_rejects_tampered_steps(self):
        stmt = (('add', x, D.Z), x)
        p = I.Prover(self.th)
        c = p.prove(*stmt)
        self.assertTrue(K.check(self.sig, self.defs, p.library(), (stmt, c))[0])
        tag, var, m, cb, cs = c[-1] if c[0] == 'rw' else c
        broken = ('induct', var, m, cb, ('join', [], []))
        self.assertFalse(K.check(self.sig, self.defs, [], (stmt, broken))[0])
        self.assertFalse(K.check(self.sig, self.defs, [], ((('add', x, D.Z), D.Z), c))[0])

    def test_rejects_unsound_moves(self):
        goal = (('add', x, y), ('add', y, x))
        # a case split on a natural
        self.assertIn('not boolean', K.check(self.sig, self.defs, [], (goal, ('cases', x, ('join', [], []),
                                                                             ('join', [], []))))[1])
        # induction on a variable a hypothesis mentions (after splitting on eqn(x, y))
        cert = ('cases', ('eqn', x, y), ('induct', 'x', 'm', ('join', [], []), ('join', [], [])), ('join', [], []))
        self.assertIn('mentions', K.check(self.sig, self.defs, [], (goal, cert))[1])
        # a hypothesis rewrite that does not match
        self.assertFalse(K.check(self.sig, self.defs, [], (goal, ('join', [(('hyp', 0), 'lr', ())], [])))[0])


if __name__ == '__main__':
    unittest.main()
