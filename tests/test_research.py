"""Integrated sessions, falsification, control arms, adversarial checks and replay."""
from copy import deepcopy
from itertools import permutations
import json
from pathlib import Path
import random
from tempfile import TemporaryDirectory
import unittest

import research
from inquiry import lab
from tests.test_full import mission


def prefix(body, n=600):
    return mission('total(y,integers(1,n),total(x,integers(1,y),'+body+'))', n=n)


def index(lo, hi, offset=0):
    return mission('count(n,integers(lo,hi),count(d,integers(1,n),(n+b)%d==0)==2)',
                   lo=lo, hi=hi, b=offset)


def order(n, pairs):
    guard = ' and '.join(f'p[{i}]<p[{j}]' for i, j in pairs)
    return mission('exists(p,permutations(integers(1,n)),'+guard+')', n=n)


def train(v):
    data = lab.initial()
    a = lab.B.Arena()
    key = lab.identity(a, lab.statement(a, v))
    lab.enqueue(data, v, dict(task_digest=key, paid=100))
    receipt = lab.study(data, 180000)
    assert receipt['events'][-1]['action'] == 'promote', receipt
    return data


class Laboratory(unittest.TestCase):
    def setUp(self):
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.path = Path(d.name)/'q.json'
        self.db = self.path.with_suffix('.db')

    def job(self, statement, ref=None, *, mode='full', allowance=180000, cap=100000):
        self.path.write_text(json.dumps(statement))
        with research.Session(self.db) as session:
            r = session.process(self.path, cap, research=allowance, mode=mode,
                                reference=ref, details=True)
            self.assertLessEqual(r['solve'], cap)
            self.assertLessEqual(r['research']['work'], allowance)
            self.assertLessEqual(r['boundary']['submissions'], 1)
            self.assertEqual(r['paid'], r['solve']+r['research']['work'])
            self.assertEqual(r['solve'], sum(r['report']['ledger'].values()))
            return r

    def test_failed_job_can_teach_without_key_and_reopen_after_restart(self):
        miss = self.job(prefix('x'), allowance=0)
        self.assertEqual(miss['status'], 'unsolved')
        self.assertEqual(miss['research']['queued'], miss['task'])
        with research.Session(self.db) as session:
            old = session.status()
            low = session.study(5)
            self.assertEqual(low['paid'], 5)
            self.assertFalse(session.status()['inventory']['research']['methods'])
            event = session.study(100000)
            actions = [e['action'] for e in event['research']['events']]
            self.assertIn('refute', actions)
            self.assertEqual(actions[-1], 'promote')
            s = session.status()
            self.assertEqual(s['paid'], old['paid']+5+event['paid'])
        r = self.job(prefix('x', 731), sum((732-i)*i for i in range(1,732)), mode='frozen')
        self.assertEqual(r['route'], 'inquiry')
        self.assertTrue(r['report']['routes'][0]['evidence']['novel'])
        with research.Session(self.db) as session:
            self.assertEqual(s['digest'], session.status()['digest'])
            undo = session.rollback()
            self.assertFalse(undo['inventory']['research']['methods'])
            self.assertGreater(undo['paid'], s['paid'])

    def test_composition_and_flat_ablation(self):
        for mode in ('full','flat'):
            self.db = self.path.with_suffix('.'+mode)
            self.job(prefix('x'), mode=mode)
            r = self.job(prefix('x*x*x'), mode=mode)
            event = r['research']['inquiry']['events'][-1]
            if mode == 'flat':
                self.assertEqual(event['action'], 'defer')
                continue
            self.assertEqual(len(event['components']), 1)
            r = self.job(mission('count(z,integers(1,950),total(i,integers(1,z),i*i*i)>0)'), 950)
            self.assertEqual(r['research']['verified_use'], event['method'])
            self.assertEqual(r['route'], 'inquiry')

    def test_bad_grade_quarantines_method(self):
        self.job(prefix('x'))
        r = self.job(prefix('x', 713), -9)
        self.assertEqual(r['status'], 'wrong')
        with research.Session(self.db) as session:
            methods = session.status()['inventory']['research']['methods']
            self.assertTrue(methods[r['research']['quarantine']]['disabled'])

    def test_no_spurious_promotions_for_unsupported_or_frozen(self):
        for mode in ('memory','frozen'):
            r = self.job(index(100,2000), mode=mode)
            self.assertNotIn('queued', r['research'])
        data = lab.initial()
        v = mission('maximum(x,integers(1,None),x,x*x>=1)')
        a = lab.B.Arena()
        lab.enqueue(data, v, dict(task_digest=lab.identity(a,lab.statement(a,v)),paid=10))
        self.assertEqual(lab.study(data,1000)['events'][-1]['action'],'defer')
        self.assertFalse(data['methods'])
        self.assertTrue(data['pending'])

    def test_order_certificates_against_enumeration(self):
        rng = random.Random(411)
        data = train(order(4, [(2,3),(1,0)]))
        for _ in range(64):
            n = rng.randint(2,6)
            pairs = [tuple(rng.sample(range(n), 2)) for _ in range(rng.randint(1,13))]
            expected = any(all(p[i]<p[j] for i,j in pairs) for p in permutations(range(n)))
            got = lab.attempt(order(n,pairs), data, 100000)
            self.assertIs(got['answer'], expected)
        # A model that blocks every vertex does not prove infeasibility.
        bad = deepcopy(data)
        item = next(iter(bad['methods'].values()))
        a = lab.B.Arena()
        item['program'] = a.pack(a.call('lab/constant', a.atom(1)))
        self.assertEqual(lab.attempt(order(3,[(0,1)]),bad,5000)['status'],'no_candidate')
        with self.assertRaises(ValueError):
            lab.validate(bad)

    def test_recheck_shift_even_after_training_on_unshifted(self):
        data = train(index(2,48))
        got = lab.attempt(index(1,88,1), data, 100000)
        self.assertEqual(got['status'], 'no_candidate')
        self.assertIn('identity', got['evidence']['trials'][0]['reason'])
        for n in (2, 6, 19, 115):
            # Different parent and payload from the training query.
            v = mission('total(z,integers(-4,n),total(t,integers(1,12),t+z,z%t==0))',n=n)
            ans = sum(t+z for z in range(-4,n+1) for t in range(1,13) if z%t==0)
            self.assertEqual(lab.attempt(v,data,100000)['answer'], ans)

    def test_unproved_polynomial_and_empty_ranges(self):
        data = train(prefix('x'))
        for body in ('x*x', 'x/(x+1)', 'x+1'):
            self.assertEqual(lab.attempt(prefix(body),data,100000)['status'], 'no_candidate')
        v = mission('total(z,integers(2,1),z)')
        self.assertEqual(lab.attempt(v,data,10000)['answer'],0)
        v = mission('total(z,integers(-12,4),z)')
        self.assertEqual(lab.attempt(v,data,10000)['answer'],sum(range(-12,5)))
