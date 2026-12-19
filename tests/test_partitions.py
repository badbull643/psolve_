"""Small direct enumeration, source guards, proof data and library transfer."""
from copy import deepcopy
from itertools import product
from pathlib import Path
import random
import tempfile
import unittest

from tests.test_invention import lab, export
import invention
import mask_programs
from partition_search import represent
from psolve.universal_discovery import Exhausted
from harness.representations.audit import audit

ROOT = Path(__file__).resolve().parents[1]


def leader(n, mapping, strict, stop=None, extra='', domain=None):
    def read(i):
        return 's['+mapping.replace('@', i)+']'
    domain = domain or f'sequences(integers(0,1),{n})'
    stop = stop if stop is not None else n-1
    return (f'count(s,{domain},forall(r,integers(1,{stop}),' +
            ('' if strict else f'forall(t,integers(0,{n-1}),s[t]=={read("t")}) or ') +
            f'exists(u,integers(0,{n-1}),s[u]<{read("u")} and '
            f'forall(v,integers(0,u-1),s[v]=={read("v")}))){extra})')


def solve_local(term, mode='search', memory=None):
    run = lab(term)
    run.representation = mode
    run.memory = memory
    result = represent(run)
    audit(dict(details=run.detail, operations=run.events), result)
    return result, run


def matches(n, length, target, domain=None):
    d = domain or f'sequences(integers(0,1),{n})'
    return f'count(s,{d},count(i,integers(0,{length-1}),s[i]==s[i+1])=={target})'


class Partitions(unittest.TestCase):
    def test_all_binary_orbits(self):
        for n in range(3, 9):
            for reflect, strict in product((False, True), repeat=2):
                mapping = f'(r-@ if r>={n} else r+@)%{n}' if reflect else f'(r+@)%{n}'
                stop = 2*n-1 if reflect else n-1
                term = leader(n, mapping, strict, stop)
                count = 0
                for word in product((0, 1), repeat=n):
                    images = [word[i:]+word[:i] for i in range(1, n)]
                    if reflect:
                        flipped = word[::-1]
                        images.extend(flipped[i:]+flipped[:i] for i in range(n))
                    count += word < min(images) if strict else word <= min(images)
                self.assertEqual(solve_local(term)[0], count)
                if not strict:
                    self.assertEqual(solve_local(term, 'average')[0], count)

    def test_lift_invariant_local_factors(self):
        for n in range(3, 8):
            extra = (f' and total(i,integers(0,{n-1}),s[i])=={n}'
                     f' and forall(j,integers(0,{n-1}),s[j]!=s[(j+1)%{n}])')
            for domain in [f'functions(integers(0,{n-1}),integers(0,2))',
                           f'colourings(integers(0,{n-1}),3)']:
                term = leader(n, f'(@+r)%{n}', False, extra=extra, domain=domain)
                want = sum(sum(w) == n and all(x != w[i-1] for i, x in enumerate(w))
                           and all(w <= w[i:]+w[:i] for i in range(1, n))
                           for w in product(range(3), repeat=n))
                self.assertEqual(solve_local(term)[0], want)

    def test_join_and_witness(self):
        term = matches(7, 3, 1)
        with self.assertRaises(invention.Refusal):
            solve_local(term, 'single')
        result, run = solve_local(term)
        self.assertEqual(result, 48)
        evidence = dict(details=run.detail, operations=run.events)
        self.assertTrue(run.detail['partition_system']['extensions'])
        bad = deepcopy(evidence)
        bad['details']['partition_system']['extensions'][0]['witness'][0][1] += 1
        with self.assertRaises(ValueError):
            audit(bad, result)
        bad = deepcopy(evidence)
        bad['operations'][-1]['coefficients'][0][0] += 1
        with self.assertRaises(ValueError):
            audit(bad, result)

    def test_exact_repeated_and_overlapping_reads(self):
        rng = random.Random(125)
        for _ in range(40):
            n, k = rng.randint(4, 8), rng.randrange(5)
            step = rng.randint(1, n)
            term = (f'count(s,sequences(integers(0,1),{n}),{k}<=count(i,integers(0,3),'
                    f's[i]==s[(i+{step})%{n}]) and count(j,integers(0,{n-1}),s[j]==1)==2)')
            expected = sum(sum(w) == 2 and k <= sum(w[i] == w[(i+step)%n] for i in range(4))
                           for w in product(range(2), repeat=n))
            self.assertEqual(solve_local(term)[0], expected)

    def test_block_comparisons(self):
        term = ('count(s,sequences(integers(0,1),8),count(i,integers(0,2),'
                'forall(j,integers(0,1),s[2*i+j]==s[2*i+2+j]))==1)')
        expected = sum(sum(w[i:i+2] == w[i+2:i+4] for i in (0, 2, 4)) == 1
                       for w in product(range(2), repeat=8))
        self.assertEqual(solve_local(term)[0], expected)

    def test_recheck_transferred_recipe(self):
        _, r = solve_local(matches(8, 3, 1))
        memory = mask_programs.memory()
        mask_programs.learn(memory, dict(task_digest='test', routes=[dict(name='invention',
            status='candidate', evidence=dict(details=r.detail, operations=r.events))]))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)/'book.json'
            mask_programs.save(path, memory)
            saved = mask_programs.memory(path)
        ans, warm = solve_local(matches(10, 3, 1, 'colourings(integers(0,9),3)'), memory=saved)
        self.assertEqual(ans, 3*3*4*3**6)
        self.assertTrue(warm.events[0]['reused'])
        ans, changed = solve_local(matches(7, 3, 2), memory=saved)
        self.assertEqual(ans, 48)
        self.assertFalse(changed.events[0]['reused'])
        self.assertTrue(changed.events[0]['rejected'])
        prior = export(r)
        prior[0]['coefficients'][0][0] += 1
        altered = lab(matches(7, 3, 1), prior)
        self.assertEqual(represent(altered), 48)
        self.assertFalse(altered.events[0]['reused'])

    def test_invalid_reductions_refused(self):
        ok = leader(6, '(@+r)%6', False)
        for term in (ok.replace('0,u-1','1,u-1'), ok.replace('t+r','t+1'),
                     ok.replace('v+r','v+u'), leader(6,'(@+r)%6',False,stop=1),
                     leader(6,'r%6',False), leader(6,'(@+r)%6',True,stop=6),
                     leader(6,'(@+r)%6',False,extra=' and s[0]==1'),
                     leader(6,'(@+r)%6',False,extra=' and count(j,integers(0,0),s[j]==s[j+1])==1')):
            with self.subTest(term=term), self.assertRaises(invention.Refusal):
                solve_local(term)
        with self.assertRaises(invention.Refusal):
            solve_local(leader(6,'(@+r)%6',True), 'average')

    def test_ablation_and_meter(self):
        term = matches(12, 4, 1)
        with self.assertRaisesRegex(invention.Refusal, 'withheld'):
            represent(lab(term, ablate=True))
        r = lab(term)
        r.m.cap = r.m.paid + 200
        with self.assertRaises(Exhausted):
            represent(r)
        self.assertEqual(sum(r.m.count.values()), r.m.cap)
