"""The genesis engine: B3 operations, the search, question graphs and the order rule (engine/genesis)."""
import random
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))

from genesis import b3, fast, loop, qgraph, search     # noqa: E402
from psolve.base_objects import Arena                   # noqa: E402

MOD = ('until', ('le', ('in', 1), ('x',)), ('sub', ('x',), ('in', 1)), ('in', 0))


def run(p, *inputs, lib=None):
    return b3.run(p, tuple(inputs), b3.Meter(100_000), lib=lib)


class Operations(unittest.TestCase):
    def test_the_instruction_set_has_no_remainder_division_or_power(self):
        for op in ('mod', 'floordiv', 'pow', 'max', 'min', 'sort'):
            self.assertNotIn(op, b3.OPS)
        self.assertEqual(set(b3.FAMILIES), {'combine', 'separate', 'transform', 'compare', 'collect', 'abstract',
                                             'repeat', 'arith'})

    def test_families_on_tuples(self):
        t = (3, 1, 3, 2)
        self.assertEqual(run(('reverse', ('in', 0)), t), (2, 3, 1, 3))
        self.assertEqual(run(('group', ('x',), ('in', 0)), t), ((3, 3), (1,), (2,)))
        self.assertEqual(run(('restrict', ('lt', ('x',), ('k', 2)), ('in', 0)), t), (1,))
        self.assertEqual(run(('fold', ('add', ('acc',), ('x',)), ('k', 0), ('in', 0)), t), 9)
        # quotient, built from group then cancel: each class's first member
        self.assertEqual(run(('map', ('child', ('x',), ('k', 0)), ('group', ('x',), ('in', 0))), t), (3, 1, 2))

    def test_undefined_is_never_a_value(self):
        for p, args in ((('div', ('in', 0), ('k', 0)), (3,)), (('child', ('in', 0), ('k', 2)), ((1,),)),
                        (('until', ('k', True), ('x',), ('in', 0)), (1,))):
            with self.assertRaises(b3.Undefined):
                run(p, *args)

    def test_a_rebuilt_remainder(self):
        for a in range(0, 30):
            for k in range(1, 7):
                self.assertEqual(run(MOD, a, k), a % k)

    def test_programs_are_b_objects(self):
        A = Arena()
        x, y = b3.to_b(A, MOD), b3.to_b(A, MOD)
        self.assertIs(x, y)                                  # interned


class Search(unittest.TestCase):
    def test_the_python_search_finds_a_small_program(self):
        ex = [((a, b), a*b+a) for a, b in [(2, 3), (4, 1), (0, 5), (3, 3)]]
        got = search.Search(ex, max_cost=6).run()
        self.assertIsNotNone(got)
        self.assertTrue(all(run(got[0], *i) == t for i, t in ex))

    def test_the_c_search_agrees_with_the_reference(self):
        rng = random.Random(1)
        ex = [((a, b), (a+b)*a) for a, b in ((rng.randint(0, 9), rng.randint(0, 9)) for _ in range(5))]
        prog, cost, work, log = fast.enumerate_(ex, max_cost=6, budget=10**9)
        self.assertIsNotNone(prog)
        self.assertTrue(all(run(prog, *i) == t for i, t in ex))

    def test_with_an_order_from_solutions_remainder_is_rebuilt(self):
        sols = [('add', ('in', 0), ('k', 1)), ('sub', ('in', 0), ('in', 1)), ('mul', ('in', 0), ('in', 0)),
                ('add', ('in', 0), ('in', 1))]
        order = loop.propose_order(sols, {})
        self.assertEqual(order['add'], 1)
        self.assertEqual(order['pair'], 3)                   # builds a structure no solution needed
        self.assertEqual(order['until'], 2)
        ex = [((a, k), a % k) for a, k in [(11, 5), (8, 3), (3, 7), (12, 4), (9, 2), (0, 5)]]
        prog, cost, work, log = fast.enumerate_(ex, order=order, max_cost=10, budget=2*10**9)
        self.assertIsNotNone(prog)
        for a in range(40):
            for k in range(1, 9):
                self.assertEqual(run(prog, a, k), a % k)

    def test_a_library_call_shortens_a_program(self):
        lib = {'m': (2, MOD)}
        ex = [((a, k), a % k == 0) for a, k in [(12, 4), (13, 4), (9, 3), (10, 3), (0, 7), (6, 5)]]
        prog, cost, work, log = fast.enumerate_(ex, lib=lib, max_cost=5, budget=10**9)
        self.assertIsNotNone(prog)
        self.assertEqual(prog[0], 'eq')


class Questions(unittest.TestCase):
    TERM = 'count(x, integers(1, N), (x % a == 0) or (x % b == 0))'

    def test_a_question_as_a_graph_shares_its_parts(self):
        nodes, edges, root = qgraph.graph('(x % a) + (x % a)')
        self.assertEqual(nodes.count('x % a'), 1)
        A = Arena()
        self.assertIs(qgraph.to_b(A, 'x % a == 0'), qgraph.to_b(A, 'x % a == 0'))

    def test_subquestions_rename_free_variables_and_keep_signs(self):
        qs = qgraph.subquestions([dict(term=self.TERM, parameters=dict(N=100, a=3, b=5))])
        texts = {q['text'] for q in qs}
        self.assertIn('v0 % v1', texts)
        self.assertIn('v0 % v1 == 0', texts)
        self.assertTrue(any(t.startswith('count(x, integers(1, v0)') for t in texts))
        q = next(q for q in qs if q['text'] == 'v0 % v1')
        self.assertEqual(q['nonneg'], [True, True])

    def test_yes_no_examples_need_both_answers(self):
        q = dict(text='v0 == v1 + 1000', vars=2, nonneg=[True, True])

        def evaluate(m, params, cap):
            return dict(status='done', value=params['v0'] == params['v1']+1000)
        self.assertEqual(qgraph.examples(q, random.Random(0), evaluate, 10), [])


if __name__ == '__main__':
    unittest.main()
