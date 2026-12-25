"""The derivation route: shapes, their instances, the route's answers and evidence, and connectives."""
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))
from genesis import defs as D, route as R                    # noqa: E402
from boundary import induction as K                          # noqa: E402

N, m = D.v('N'), D.v('m')
SHAPE = ('add', ('@Q', ('mod', ('@N',), ('@P',))), ('mul', ('@Q', ('@P',)), ('quot', ('@N',), ('@P',))))


class Shapes(unittest.TestCase):
    def test_abstract_and_instantiate(self):
        term = ('q1', N, m)
        rhs = ('add', ('q1', ('mod', N, m), m), ('mul', ('q1', m, m), ('quot', N, m)))
        s = R.abstract_statement(rhs, term, ['N', 'm'])
        self.assertEqual(s, SHAPE)
        other = ('q7', N, D.v('a'), D.v('b'))
        p = ('mul', D.v('a'), D.v('b'))
        inst = R.instantiate(s, other, ['N', 'a', 'b'], p)
        self.assertEqual(inst, ('add', ('q7', ('mod', N, p), D.v('a'), D.v('b')),
                                ('mul', ('q7', p, D.v('a'), D.v('b')), ('quot', N, p))))

    def test_book_round_trip(self):
        import tempfile
        with tempfile.TemporaryDirectory() as d:
            path = Path(d)/'s.json'
            R.save_book([dict(shape=SHAPE, origin='x')], path)
            self.assertEqual(R.load_book(path), [dict(shape=SHAPE, origin='x')])


class Route(unittest.TestCase):
    def run_route(self, term, params, book):
        return R.route(dict(mission=dict(term=term, parameters=params), checks=dict(induction=K.check)), 1_000_000,
                       book=book)

    def test_learned_shape_transfers(self):
        book = [dict(shape=SHAPE, origin='test')]
        cases = [('total(x, integers(1, N), x % m)', dict(N=5000, m=7), lambda: sum(x % 7 for x in range(1, 5001))),
                 ('count(x, integers(1, N), (x % a == 0) or (x % b == 0))', dict(N=4000, a=6, b=10),
                  lambda: sum(1 for x in range(1, 4001) if x % 6 == 0 or x % 10 == 0))]
        for term, params, ref in cases:
            out = self.run_route(term, params, book)
            self.assertEqual(out['status'], 'candidate', term)
            self.assertEqual(out['answer'], ref())
            self.assertIn(out['kind'], ('proved', 'conjecture'))
            self.assertLessEqual(out['paid'], 1_000_000)

    def test_no_book_no_answer(self):
        out = self.run_route('total(x, integers(1, N), x % m)', dict(N=100, m=3), [])
        self.assertEqual(out['status'], 'no_candidate')
        self.assertEqual(out['paid'], 0)

    def test_shape_that_fails_is_not_used(self):
        wrong = ('mul', ('@Q', ('@P',)), ('quot', ('@N',), ('@P',)))      # drops the remainder
        out = self.run_route('total(x, integers(1, N), x % m)', dict(N=1000, m=7), [dict(shape=wrong, origin='t')])
        self.assertEqual(out['status'], 'no_candidate')

    def test_outside_the_language(self):
        out = self.run_route('total(x, integers(2, N), x)', dict(N=10), [dict(shape=SHAPE)])
        self.assertEqual(out['status'], 'not_applicable')


class Connectives(unittest.TestCase):
    def test_or_and_not_from_the_ground_up(self):
        term, th, ps = D.translate('count(x, integers(1, N), (x % a == 0) or not (x % b == 0))')
        for name in ('or', 'not'):
            self.assertIn(name, th.eqs)
        for n_, a, b in [(30, 4, 6), (17, 3, 5)]:
            want = sum(1 for x in range(1, n_+1) if x % a == 0 or not x % b == 0)
            self.assertEqual(th.value(term, dict(N=n_, a=a, b=b)), want)
        K.check_lemmas(th.signature(), th.definitions(), [])     # the connectives pass the totality checks
        self.assertIsNone(K.check_lemmas(th.signature(), th.definitions(), [])[1])


if __name__ == '__main__':
    unittest.main()
