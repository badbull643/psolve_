"""Arithmetic from B objects and elementary operations: the programs, their compiled definitions, and the theory."""
import itertools
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))
from genesis import bkernel as BK, defs as D, induct as I      # noqa: E402
from boundary import induction as C                           # noqa: E402

REF = {'add': lambda a, b: a+b, 'mul': lambda a, b: a*b, 'pow': lambda a, b: a**b, 'sub': lambda a, b: max(0, a-b),
       'le': lambda a, b: a <= b, 'lt': lambda a, b: a < b, 'quot': lambda a, b: a//b if b else 0,
       'mod': lambda a, b: a % b if b else a}


def nat(n):
    return ((),)*n


class Kernel(unittest.TestCase):
    def test_nothing_about_numbers_is_given(self):
        """The only hand-given equations are the kernel's: B constructors and elementary operations."""
        th = BK.theory()
        given = {name for name, _, _ in BK.KERNEL}
        self.assertFalse(given & set(REF))
        for name, _, _, prog in BK.ARITHMETIC:
            ops = set()

            def walk(p):
                if isinstance(p, tuple) and p and isinstance(p[0], str):
                    ops.add(p[0])
                    for q in p[1:]:
                        walk(q)
            walk(prog)
            self.assertLessEqual(ops-{'in', 'acc', 'x', 'k', 'call'},
                                 {'join', 'push', 'pair', 'first', 'second', 'rest', 'same', 'choose', 'fold'}, name)
        self.assertIsNone(C.check_lemmas(th.signature(), th.definitions(), [])[1])

    def test_programs_definitions_and_python_agree(self):
        th = BK.theory()
        D.SPEED = False
        try:
            slow = D.make_evaluator(th)
            for name, f in REF.items():
                for i, j in itertools.product(range(6), range(5)):
                    if name == 'pow' and i > 4:
                        continue
                    r = BK.b3_run(name, nat(i), nat(j))
                    rv = len(r) if isinstance(r, tuple) else r
                    self.assertEqual(rv, f(i, j), (name, i, j))
                    self.assertEqual(slow((name, D.num(i), D.num(j)), {}), f(i, j), (name, i, j))
        finally:
            D.SPEED = True

    def test_compiled_folds_are_structural(self):
        th = BK.theory()
        folds = [n for n in th.order if '.f' in n]
        self.assertTrue(folds)
        for n in folds:
            heads = [l[1][0] for l, _ in th.eqs[n]]
            self.assertEqual(heads, ['Z', 'S'], n)


class Theory(unittest.TestCase):
    def test_laws_proved_from_b(self):
        th = BK.theory()
        p = I.Prover(th, step_limit=20_000)
        I.explore(p)
        self.assertIsNone(C.check_lemmas(th.signature(), th.definitions(), p.library())[1])
        x, y, z = D.v('x'), D.v('y'), D.v('z')
        for l, r in [(('add', x, y), ('add', y, x)), (('mul', x, y), ('mul', y, x)),
                     (('add', ('add', x, y), z), ('add', x, ('add', y, z))),
                     (('mul', x, ('add', y, z)), ('add', ('mul', x, y), ('mul', x, z)))]:
            self.assertTrue(p.joinable(l, r, robust=True), D.show(l))
        # and a closed form, through the compiled definitions
        term, tq, _ = D.translate('total(x, integers(1, n), x * x)', th)
        n = D.v('n')
        goal = (('mul', D.num(6), term), ('mul', n, ('mul', D.S(n), D.S(('add', n, n)))))
        q = p.child(tq)
        c = q.prove(*goal)
        self.assertIsNotNone(c)
        self.assertTrue(C.check(tq.signature(), tq.definitions(), q.library(), (goal, c))[0])

    def test_subtraction_and_order_translate(self):
        th = BK.theory()
        term, tq, ps = D.translate('count(x, integers(1, N), x - a < b)', th)
        for N, a, b in [(10, 3, 2), (7, 0, 4)]:
            self.assertEqual(tq.value(term, dict(N=N, a=a, b=b)), sum(1 for x in range(1, N+1) if max(0, x-a) < b))


if __name__ == '__main__':
    unittest.main()
