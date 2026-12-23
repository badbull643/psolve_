"""The elementary language and the searches that rebuild supplied pieces from it (comparison 14)."""
import random
import unittest
from math import gcd

import numpy as np

import questions_worker as worker  # noqa: F401  (puts engine/ on the path)
import claims
import elementary as el
import recover as rc
from boundary import box
from psolve.universal_discovery import Meter


def random_question(rng):
    axes = rng.randrange(1, 4)
    sizes = [rng.choice((None, 1, 2, 5, 40)) for _ in range(axes)]
    p = {}
    for _ in range(rng.randrange(1, 6)):
        e = tuple(rng.randrange(0, 3) for _ in range(axes))
        p[e] = p.get(e, 0)+rng.choice((-1, 1))*rng.randrange(1, 30)*rng.choice((1, 1, 3, 9))
    p = {e: c for e, c in p.items() if c}
    return (p or {(0,)*axes: 1}), sizes


def gcd_copy(p, s):
    one = (0,)*len(s)
    g = gcd(*(v for e, v in p.items() if e != one))
    return bool(g and p.get(one, 0) % g)


class Language(unittest.TestCase):
    def setUp(self):
        rng = random.Random(5)
        self.questions = [random_question(rng) for _ in range(400)]
        self.pool = el.Pool(self.questions)

    def test_termwise_program_is_the_engine_copy(self):
        fast = self.pool.answers(el.TERMWISE)
        for (p, s), f in zip(self.questions, fast):
            copy = claims.Cell(list(s), Meter(10**12)).plain(p)
            self.assertEqual(el.run(el.TERMWISE, p, s), copy)
            self.assertEqual(bool(f), copy)

    def test_gcd_program_contains_the_copy_and_is_sound(self):
        fast = self.pool.answers(el.GCD)
        for (p, s), f in zip(self.questions, fast):
            self.assertEqual(el.run(el.GCD, p, s), bool(f))
            one = (0,)*len(s)
            g = gcd(*(v for e, v in p.items() if e != one))
            if gcd_copy(p, s) and g < el.K:       # k ranges over 2..K-1, so a larger gcd is out of reach
                self.assertTrue(f)
            if f:
                self.assertTrue(box.never_zero(p, s))

    def test_both_evaluators_agree_on_random_programs(self):
        rng = random.Random(9)
        g = rc.Generator(rng, ('C', 'T', 'A', 'K', 'KT'))
        small = self.questions[:60]
        pool = el.Pool(small)
        checked = 0
        for _ in range(300):
            prog = g.gen('bool', 'C', rng.choice((2, 3, 4)))
            fast = pool.answers(prog)
            exact = [el.run(prog, p, s) for p, s in small]
            self.assertEqual(list(map(bool, fast)), exact, el.show(prog))
            checked += 1
        self.assertEqual(checked, 300)


class Boundary(unittest.TestCase):
    def test_never_zero_is_sound_on_a_grid(self):
        rng = random.Random(3)
        for _ in range(300):
            p, s = random_question(rng)
            s = [n if n is not None else 6 for n in s]
            if box.never_zero(p, s):
                from itertools import product
                for x in product(*[range(n) for n in s]):
                    self.assertNotEqual(rc.value(p, x), 0)

    def test_made_counterexamples_are_certified(self):
        rng = random.Random(4)
        answers = []
        for _ in range(200):
            p, s = random_question(rng)
            answers.append((p, s, box.settles(p, s)))
        made = rc.made_counterexamples('termwise', answers, random.Random(1), 50)
        self.assertTrue(made)
        for p, s, y in made:
            self.assertFalse(y)
            self.assertFalse(box.settles(p, s))
        answers = [(p, s, box.never_zero(p, s)) for p, s, _ in answers]
        made = rc.made_counterexamples('gcd', answers, random.Random(1), 50)
        self.assertTrue(made)
        for p, s, y in made:
            self.assertFalse(box.never_zero(p, s))


class Searches(unittest.TestCase):
    def test_conjunctions_find_the_gcd_argument_among_distractors(self):
        rng = random.Random(8)
        answers = []
        while len(answers) < 120:
            p, s = random_question(rng)
            k = rng.choice((2, 3, 4, 9))
            p = {e: (c*k if any(e) else c) for e, c in p.items()}
            answers.append((p, s, box.never_zero(p, s)))
        answers += rc.made_counterexamples('gcd', answers, random.Random(2), 120)
        pool = el.Pool([(p, s) for p, s, _ in answers])
        truth = np.array([y for *_, y in answers])
        needed = [('all', 'KT', ('eq', ('mod', ('c',), ('k',)), ('const', 0)), ('lt', ('const', 0), ('sum', 'A', ('e',)))),
                  ('any', 'KT', ('lt', ('const', 0), ('mod', ('c',), ('k',))))]
        g = rc.Generator(random.Random(1), ('K', 'KT', 'T', 'A', 'C'))
        feats = []
        for prog in needed+[('all', 'KT', g.gen('bool', 'KT', 3)) for _ in range(150)]:
            ctx, v = pool.evaluate(prog)
            if ctx == 'K':
                feats.append((prog, v > 0.5))
        rng.shuffle(feats)
        found = rc.combine(pool, truth, dict(C=[], K=feats))
        self.assertIsNotNone(found)
        right, _, prog = found
        said = pool.answers(prog)
        self.assertFalse((said & ~truth).any())
        self.assertGreaterEqual(right, int((pool.answers(el.GCD) & truth).sum()))

    def test_program_substitute_is_used_only_when_switched_off(self):
        claims.OFF.clear()
        claims.SUBSTITUTE.clear()
        calls = []

        def spy(p, s, m):
            calls.append(1)
            return False
        cell = claims.Cell([None, None], Meter(10**9))
        claims.SUBSTITUTE['gcd'] = spy
        try:
            cell.equal({(1, 0): 3, (0, 0): 1}, {})
        except claims.Question:
            pass
        self.assertEqual(calls, [])
        claims.OFF.add('gcd')
        try:
            try:
                cell.equal({(1, 0): 3, (0, 0): 1}, {})
            except claims.Question:
                pass
            self.assertEqual(calls, [1])
        finally:
            claims.OFF.clear()
            claims.SUBSTITUTE.clear()


if __name__ == '__main__':
    unittest.main()
