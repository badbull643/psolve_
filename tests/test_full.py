"""Coverage, transfer, failed hypotheses and the shared transaction boundary."""
from copy import deepcopy
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import random
import unittest

import full
import bound_methods as L
import obligations as O
import vocabulary as V
from tests.test_v2 import inverse

ROOT = Path(__file__).resolve().parents[1]
STEP = ROOT/'harness/step1'
ANSWERS = json.loads((STEP/'answers.json').read_text())


def mission(term, **params):
    return dict(schema='psolver-v185', kind='evaluate', term=term, parameters=params)


def cut(k, lo, b):
    term = 'count(t,tuples(integers(1,None),integers(lo,None)),k*t[0]+t[1]<=b)'
    ref = sum(k*x+y <= b for x, y in product(range(1, b+1), range(lo, b+1)))
    return mission(term, k=k, lo=lo, b=b), ref


TRAIN = [(1, 1, 10), (1, 2, 14), (1, 3, 18), (1, 4, 19),
         (2, 3, 15), (3, 5, 22), (4, 7, 30), (5, 8, 40)]


class Release(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name)/'worker.db'
        self.path = self.db.with_suffix('.json')

    def job(self, problem, answer, mode='full', research=100000, budget=1000000):
        self.path.write_text(json.dumps(problem))
        with full.Session(self.db) as s:
            r = s.process(self.path, budget, mode=mode, research=research, remaining=64,
                          reference=answer, details=True)
        self.assertEqual(r['solve'], sum(r['report']['ledger'].values()))
        self.assertLessEqual(r['boundary']['submissions'], 1)
        self.assertLessEqual(r['solve'], budget)
        self.assertLessEqual(r['research']['work'], research)
        self.assertEqual(r['paid'], r['solve']+r['research']['work'])
        if 'extension' in r:
            route = r['report']['routes'][-1]
            self.assertEqual(route['paid'], sum(route['ledger'].values()))
        return r

    def status(self):
        with full.Session(self.db) as s:
            return s.status()

    def test_previously_unresolved(self):
        for key in ('A03', 'A09', 'A11', 'A15'):
            problem = json.loads((STEP/'enc_v188'/(key+'.json')).read_text())
            r = self.job(problem, ANSWERS[key])
            self.assertEqual((r['status'], r['route'], r['answer']),
                             ('solved', 'obligations', ANSWERS[key]))

    def test_composition_restart_and_rollback(self):
        rows = [self.job(*cut(*args)) for args in TRAIN]
        self.assertTrue(all(r['status'] == 'solved' for r in rows))
        events = [r['research']['obligations']['events'] for r in rows]
        name = next(e['name'] for e in events[1] if e['action'] == 'nominate')
        child = next(e for e in events[5] if e['action'] == 'nominate')
        self.assertIn(name, child['body'])
        self.assertTrue(any(e['action'] == 'promote' and e['calls'] == [child['name'], name]
                            for e in events[6]))
        self.assertTrue(any(e['action'] == 'use' and e['calls'] == [child['name'], name]
                            for e in events[7]))
        before = self.status()
        self.job(*cut(3, 4, 33), mode='frozen')
        self.assertEqual(self.status()['digest'], before['digest'])
        with full.Session(self.db) as s:
            paid = s.status()['paid']
            after = s.rollback()
        self.assertEqual(paid, after['paid'])
        self.assertNotEqual(before['digest'], after['digest'])

    def test_replay_and_rejection_cannot_promote(self):
        for args in TRAIN[:2]:
            self.job(*cut(*args))
        self.job(*cut(*TRAIN[1]))
        old = self.status()['digest']
        r = self.job(cut(*TRAIN[2])[0], -1)
        self.assertTrue(r['rejected'])
        self.assertEqual(old, self.status()['digest'])
        self.assertNotIn('reference', json.dumps(self.status()))

    def test_exhaustion_is_atomic(self):
        old = self.status()['digest']
        r = self.job(*cut(*TRAIN[0]), research=1)
        self.assertEqual('budget', r['research']['obligations']['status'])
        self.assertEqual(self.status()['digest'], old)
        r = self.job(*cut(*TRAIN[0]), budget=5)
        self.assertEqual(r['status'], 'unsolved')
        self.assertEqual(self.status()['digest'], old)

    def test_union_support_is_complete_and_counts_overlaps_once(self):
        p = mission('count(t,tuples(integers(1,None),integers(1,None)),'
                    't[0]<=5 and (t[1]<=2 or t[1]==9))')
        r = self.job(p, 15)
        self.assertEqual(r['status'], 'solved')
        self.assertEqual(r['extension']['branches'], 2)
        term = ('count(t,tuples(integers(1,None),integers(1,None)),'
                '(t[0]<=3 or t[0]<=5) and (t[1]<=2 or (t[1]==9 or t[1]==1)))')
        self.assertEqual(self.resolve(term)['answer'], 15)
        self.assertEqual(self.resolve('count(x,integers(1,None),x<1 or x==7)')['answer'], 1)

    def test_unbounded_disjunct_cannot_be_dropped(self):
        p = mission('count(t,tuples(integers(1,None),integers(1,None)),'
                    't[0]<=5 and (t[1]<=2 or t[1]*t[1]==81))')
        r = self.job(p, 15)
        self.assertEqual(r['status'], 'unsolved')
        self.assertEqual(r['boundary']['submissions'], 0)
        book = self.status()['inventory']['obligations']
        self.assertTrue(book['pending'])
        self.assertFalse(book['slots'])
        later = self.job(p, 15)
        self.assertEqual(later['extension']['prior_failure'], r['task'])

    def test_shared_v2_vocabulary(self):
        for i in (3, 7, 11):
            job = inverse(i, i+1)
            self.job(job['mission'], job['reference'])
        p = json.loads((STEP/'enc_v188/A15.json').read_text())
        r = self.job(p, 24)
        names = self.status()['inventory']['vocabulary']['available']
        self.assertTrue(set(r['extension']['v2_calls']).intersection(names))

    def test_nonmatching_prediction_falls_back(self):
        a = O.B.Arena(O.Meter(10000))
        data = L.initial()
        name = L.ident(['limit'])
        data['methods'][name] = ['limit']
        data['slots']['coupled/unit'] = dict(name=name, active=True, hits=0,
                                              sources=['x','y','z'], examples=[])
        lab = L.Lab(a, data, 'full', 'new')
        self.assertEqual(lab.cut((15, 6, 1), True), 9)
        self.assertFalse(lab.trace[0]['matched'])
        corrupt = deepcopy(data)
        corrupt['methods'][name] = ['rest']
        with self.assertRaises(ValueError):
            L.validate(corrupt)

    def resolve(self, term, **params):
        return O.resolve(mission(term, **params), 500000, L.initial(), V.initial(), 'full', 'test')

    def test_random_affine_projection(self):
        rng = random.Random(97821)
        for _ in range(100):
            a,b,c = (rng.randint(-4,4) for _ in range(3))
            m = rng.randint(-6,8)
            term = ('count(t,tuples(integers(-2,None),integers(-3,None),integers(0,None)),'
                    't[0]<=4 and t[1]<4 and t[2]<=3 and a*t[0]+b*t[1]+c*t[2]<=m)')
            r = self.resolve(term, a=a, b=b, c=c, m=m)
            ref = sum(a*x+b*y+c*z <= m for x,y,z in product(range(-2,5),range(-3,4),range(4)))
            self.assertEqual(r['answer'], ref)

    def test_guard_integrity(self):
        p = 'count(t,tuples(integers(1,None),integers(1,None)),'
        self.assertEqual(self.resolve(p+'t[0]<t[1] and t[1]<=6)')['answer'], 15)
        self.assertEqual(self.resolve(p+'t[0]<=4 and t[1]<=5 and t[0]*t[1]==4)')['answer'], 3)
        self.assertEqual(self.resolve(p+'t[0]>=9 and t[0]<4)')['answer'], 0)
        self.assertNotIn('answer', self.resolve('maximum(x,integers(1,None),x,(x*x-1)%(x+1)==0)'))
        self.assertNotIn('answer', self.resolve('forall(x,integers(1,None),x<=4)'))

    def test_prefix_constraints_and_unsupported_lookahead(self):
        term = ('count(s,sequences(integers(0,2),n),forall(k,integers(0,n),'
                'total(i,integers(0,k-1),s[i])<=k))')
        for n in range(1,7):
            ref = sum(all(sum(s[:k])<=k for k in range(n+1)) for s in product(range(3),repeat=n))
            self.assertEqual(self.resolve(term,n=n)['answer'], ref)
        self.assertNotIn('answer', self.resolve(term.replace('s[i]', 's[n-1]'), n=5))


if __name__ == '__main__':
    unittest.main()
