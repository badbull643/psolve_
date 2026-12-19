"""Independent small domains, refusal paths, library replay and transfer."""
from itertools import permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import random
import unittest

from tests.test_invention import lab
import invention
import mask_cover
import mask_programs as mp
import mask_relations
from psolve.universal_discovery import Exhausted, Meter


def execute(term, book=None, ablate=False):
    run = lab(term, ablate=ablate)
    run.memory = mp.memory() if book is None else book
    if run.task.args[1].op == 'term/dom_tuples':
        return mask_relations.tuples(run), run
    return mask_cover.reciprocal(run), run


def permutation(n, predicate, extra='', inner='i+1'):
    return (f'count(p,permutations(integers(0,{n-1})),'
            f'forall(i,integers(0,{n-1}),p[p[i]]==i) and '
            f'forall(i,integers(0,{n-1}),forall(j,integers({inner},{n-1}),{predicate})){extra})')


def rectangle(condition):
    return ('count(t,tuples(integers(-5,7),integers(-4,9)),'
            f'forall(d,integers(2,7),{condition}))')


def learn(run):
    book = mp.memory()
    report = dict(task_digest='example', routes=[dict(name='invention', status='candidate',
                  evidence=dict(details=run.detail, operations=run.events))])
    mp.learn(book, report)
    return book


class TestMasks(unittest.TestCase):
    def test_affine_bounds_and_rectangles(self):
        rng = random.Random(450)
        for _ in range(60):
            a, b, c = [rng.randint(-5, 5) for _ in range(3)]
            cond = '(t[0]%d!=1 or t[1]%d!=0) and (t[1]%d==2 or t[0]%d!=0)'
            term = rectangle(cond).replace('forall', f'{a}*t[0]+{b}*t[1]<{c} and forall')
            want = sum(a*x+b*y < c and all((x%d != 1 or y%d != 0) and (y%d == 2 or x%d != 0)
                       for d in range(2, 8)) for x, y in product(range(-5, 8), range(-4, 10)))
            self.assertEqual(execute(term)[0], want)

    def test_multiple_filters(self):
        term = rectangle('t[0]%d!=1 or t[1]%d!=0')[:-1] + ' and forall(u,integers(3,5),t[1]%u!=2))'
        want = sum(all(x%d != 1 or y%d != 0 for d in range(2, 8)) and
                   all(y%u != 2 for u in range(3, 6))
                   for x, y in product(range(-5, 8), range(-4, 10)))
        self.assertEqual(execute(term)[0], want)

    def test_disconnected_and_weighted_covers(self):
        for n in range(2, 8):
            for relation, test in [
                ('not (j<p[i] and p[i]<p[j])', lambda p, i, j: not j < p[i] < p[j]),
                ('p[i]<j or i<p[j]', lambda p, i, j: p[i] < j or i < p[j]),
                ('p[i]!=j', lambda p, i, j: p[i] != j),
            ]:
                extra = f' and count(i,integers(0,{n-1}),p[i]==i)=={n%2}'
                term = permutation(n, relation, extra)
                want = sum(all(p[p[i]] == i for i in range(n))
                           and all(test(p, i, j) for i in range(n) for j in range(i+1, n))
                           and sum(i == v for i, v in enumerate(p)) == n%2 for p in permutations(range(n)))
                self.assertEqual(execute(term)[0], want)

    def test_refuse_invalid_representations(self):
        terms = [permutation(5, 'p[i]<p[j]', inner='-1'),
                 permutation(5, 'p[i]<p[j]').replace('p[p[i]]==i', 'p[i]!=i'),
                 rectangle('t[0]%d==t[1]%d'), rectangle('t[1]%d==1').replace('2,7', '0,7'),
                 rectangle('t[0]%d==0').replace('forall(d', 'forall(t').replace('%d','%t')]
        for term in terms:
            with self.assertRaises(invention.Refusal):
                execute(term)

    def test_composition_and_replay(self):
        _, source = execute(permutation(7, 'not ((p[i]<j and not i<p[j]) or (not p[i]<j and i<p[j]))'))
        book = learn(source)
        with TemporaryDirectory() as td:
            path = Path(td)/'memory.json'
            mp.save(path, book)
            self.assertEqual(mp.memory(path), book)
            path.write_text(json.dumps({'format': 'bad'}))
            with self.assertRaises(ValueError):
                mp.memory(path)
        expr = '(t[0]%d==1 and not t[1]%d==2) or (not t[0]%d==1 and t[1]%d==2)'
        target = rectangle(f'not ((({expr}) and not t[0]%d==0) or (not ({expr}) and t[0]%d==0))')
        expected = sum(all(((x%d == 1)+(y%d == 2)+(x%d == 0))%2 == 0 for d in range(2, 8))
                       for x, y in product(range(-5, 8), range(-4, 10)))
        cold, r1 = execute(target)
        warm, r2 = execute(target, book)
        self.assertEqual((cold, warm, execute(target, dict(mp.memory(), mode='literal'))[0]), (expected,)*3)
        self.assertEqual(r2.events[0]['parents'], [book['operations'][0]['id']])
        self.assertLess(r2.m.paid, r1.m.paid)
        with self.assertRaises(invention.Refusal):
            execute(target, book, True)
        book['operations'][0]['table'] ^= 1
        with self.assertRaises(invention.Refusal):
            execute(target, book)

    def test_negative_transfer(self):
        _, source = execute(permutation(7, 'not ((p[i]<j and not i<p[j]) or (not p[i]<j and i<p[j]))'))
        book = learn(source)
        query = rectangle('(t[0]%d==1 or t[1]%d==0) and (not t[1]%d==2 or t[0]%d==3)')
        cold, a = execute(query)
        warm, b = execute(query, book)
        event = b.events[0]
        self.assertEqual(cold, warm)
        self.assertFalse(event['screen'][0]['eligible'])
        i, j = event['screen'][0]['first_collision']['rows']
        self.assertNotEqual(event['table'] >> i & 1, event['table'] >> j & 1)
        self.assertEqual(event['tested'], a.events[0]['tested'])
        self.assertNotIn('fallback', event)

    def test_budget(self):
        run = lab(rectangle('t[0]%d!=1 or t[1]%d!=0'))
        run.memory = mp.memory()
        run.m = Meter(10)
        with self.assertRaises(Exhausted):
            mask_relations.tuples(run)
        self.assertEqual(sum(run.m.count.values()), 10)
