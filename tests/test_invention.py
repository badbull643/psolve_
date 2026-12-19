"""Small independent checks of synthesis, proof restrictions and replay."""
from itertools import permutations, combinations, product
from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import solve
import entry
import invention
from invent_finite import repair_finite
from invent_image import repair_image
from invent_pairs import repair_pairs
from invent_runs import repair_runs
from invent_sum import repair_sum
from tasks.generator import mission


def lab(term, prior=(), ablate=False):
    a = entry.O.Arena(entry.U.Meter(1_000_000))
    q = entry.B.mission_task(a, mission(term, {}))
    task = entry.B.freeze_params(a, q.args[0], a.value(q.args[1]))
    return invention.Lab(task, entry.U.Meter(1_000_000), prior, ablate)


def export(l):
    return invention.prior_from(dict(routes=[dict(name='invention', evidence=dict(operations=l.events))]))


class Invention(unittest.TestCase):
    def test_sum_reuse_and_bad_recipe(self):
        one = lab('total(x,integers(-90,212),((3*x+1)//5)*((x-2)//7))')
        self.assertEqual(repair_sum(one), sum(((3*x+1)//5)*((x-2)//7) for x in range(-90,213)))
        self.assertTrue(one.events[0]['rejected'])
        prior = export(one)
        term = 'total(x,integers(-52,237),(x-12)*(x+7))'
        two = lab(term, prior)
        expected = sum((x-12)*(x+7) for x in range(-52,238))
        self.assertEqual(repair_sum(two), expected)
        self.assertTrue(two.events[0]['reused'])
        self.assertEqual(two.events[0]['tested'], 1)
        prior[0]['coefficients'][0][0] += 1
        bad = lab(term, prior)
        self.assertEqual(repair_sum(bad), expected)
        self.assertFalse(bad.events[0]['reused'])

    def test_cubic_and_conditional_refusal(self):
        self.assertEqual(repair_sum(lab('total(x,integers(2,103),x*x*x-x)')),
                         sum(x**3-x for x in range(2,104)))
        with self.assertRaises(invention.Refusal):
            repair_sum(lab('total(x,integers(1,20),x*x,x<5)'))

    def test_rank(self):
        t = lab('count(p,permutations(integers(4,10)),forall(i,integers(1,6),'
                '(i%2==1 and p[i]<p[i-1]) or (i%2==0 and p[i-1]<p[i])))')
        expected = sum(all((p[i]<p[i-1]) == bool(i%2) for i in range(1,7))
                       for p in permutations(range(4,11)))
        self.assertEqual(repair_finite(t), expected)
        with self.assertRaises(invention.Refusal):
            repair_finite(lab('count(p,permutations(integers(1,6)),p[0]<4)'))

    def test_new_collision_slope(self):
        t = lab('count(p,permutations(integers(0,6)),forall(i,integers(0,6),'
                'forall(j,integers(i+1,6),abs(p[j]-p[i])!=2*(j-i))))')
        expected = sum(all(abs(p[j]-p[i])!=2*(j-i) for i,j in combinations(range(7),2))
                       for p in permutations(range(7)))
        self.assertEqual(repair_finite(t), expected)
        self.assertIn('term/mul', t.events[0]['expression'])

    def test_midpoints(self):
        t = lab('maximum(S,subsets(integers(1,14)),card(S),forall(i,S,forall(j,S,'
                'i>=j or not member(2*j-i,S))))')
        best = max(k for k in range(15) for s in combinations(range(1,15),k)
                   if all(i+k!=2*j for i,j,k in combinations(s,3)))
        self.assertEqual(repair_finite(t), best)

    def test_scores(self):
        t = lab('minimum(S,subsets(integers(1,10)),total(i,S,i-6),forall(i,S,not member(i+1,S)))')
        self.assertEqual(repair_finite(t), -9)
        self.assertGreater(t.detail['merges'], 0)

    def test_sequence_repairs(self):
        t = lab('count(s,sequences(integers(1,15),3),total(i,integers(0,2),s[i])==20 and '
                'forall(j,integers(1,2),s[j]-s[j-1]>=3))')
        self.assertEqual(repair_runs(t), sum(sum(p)==20 and p[2]-p[1]>=3 and p[1]-p[0]>=3
                         for p in combinations(range(1,16),3)))
        u = lab('count(s,sequences(integers(1,4),4),total(i,integers(0,3),s[i])==8 and '
                'forall(j,integers(1,4),count(k,integers(0,3),s[k]<=j)>=j))', export(t))
        self.assertEqual(repair_runs(u), sum(sum(p)==8 and all(v<=i for i,v in enumerate(sorted(p),1))
                         for p in product(range(1,5), repeat=4)))
        self.assertTrue(u.events[0]['reused'])

    def test_different_image(self):
        t = lab('minimum(n,integers(1,None),n,count(t,tuples(integers(1,n),integers(1,n)),'
                't[0]<t[1] and 2*t[0]*t[0]+t[1]*t[1]==n)==2)')
        self.assertEqual(repair_image(t), next(n for n in range(1,500)
                         if sum(2*x*x+y*y==n for x,y in combinations(range(1,n+1),2))==2))
        with self.assertRaises(invention.Refusal):
            repair_image(lab('minimum(n,integers(1,None),n,count(t,tuples(integers(1,n),integers(1,n)),'
                             't[0]<t[1] and t[1]*t[1]-t[0]*t[0]==n)==2)'))

    def test_reindex(self):
        t = lab('count(f,functions(integers(0,9),integers(0,9)),forall(i,integers(0,9),'
                'f[f[i]]==i and abs(i//5-f[i]//5)+abs(i%5-f[i]%5)==1))')
        self.assertEqual(repair_pairs(t), 8)
        self.assertEqual(t.detail['width'], 2)

    def test_ablation_and_meter(self):
        t = lab('total(x,integers(1,1000),x*x)', ablate=True)
        with self.assertRaisesRegex(invention.Refusal, 'withheld'):
            repair_sum(t)
        self.assertTrue(t.events[0]['accepted'])
        r = solve.run(ROOT/'harness/invention/missions/06.json', 10000, invent=True,
                      max_submissions=0)
        self.assertLessEqual(r['paid'], 10000)
        self.assertFalse(any(t['status']=='error' for t in r['routes']))
        self.assertEqual(r['boundary']['submissions'], 0)
