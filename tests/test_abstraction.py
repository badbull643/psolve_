"""Cross-check new representations, reuse, hostile hints and their actual charges."""
from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import random
from tempfile import TemporaryDirectory
import unittest

import questions_worker as worker
from inquiry.spaces import Decline
from method_index import Knowledge
from psolve.universal_discovery import Meter
import quotient
import solve
import subset_graph
from tests.test_entry import STEP1, ANSWERS
from tests.test_full import mission
from tests.test_goals import solve_small


def equal_classes(width,k,n=5):
    guard = ' and '.join(f'x[{i}]%{k}==x[{j}]%{k}' for i in range(n) for j in range(i))
    v = mission(f'count(x,sequences(integers(0,{width-1}),{n}),{guard})')
    return v,sum(len(range(j,width,k))**n for j in range(k))


def subset(n,p):
    return mission(f'maximum(S,subsets(integers(1,{n})),card(S),forall(a,S,forall(b,S,{p})))')


class Exact(unittest.TestCase):
    def test_graph_certificate_and_existing_miss(self):
        r = solve.run(STEP1/'enc_v188/A07.json',200000,reference=ANSWERS['A07'],max_submissions=1)
        self.assertEqual((r['solved_by'],r['answer']),('represent',15))
        self.assertEqual(r['boundary']['submissions'],1)
        ev = r['routes'][0]['evidence']
        self.assertEqual(len(ev['cliques']),15)
        self.assertEqual(sorted(sum(ev['cliques'],[])),list(range(1,31)))
        self.assertTrue(all(a==b or b%a for a in ev['selected'] for b in ev['selected']))
        for g in ev['cliques']:
            self.assertTrue(all(a%b==0 or b%a==0 for a in g for b in g))
        for rows,chosen,groups in [([0,0],1,[3]),([2,1],3,[1,2]),([0,0],1,[1])]:
            with self.assertRaises(Decline):
                subset_graph.check_cover(rows,chosen,groups,Meter(100))

    def test_random_pairs_against_all_subsets(self):
        rng = random.Random(401)
        for n in range(2,10):
            for _ in range(6):
                k,a,b = rng.randrange(2,9),rng.randrange(1,6),rng.randrange(1,6)
                row,_ = solve_small(subset(n,f'({a}*a+{b}*b)%{k}!=1'))
                subsets = ([i+1 for i in range(n) if mask>>i & 1] for mask in range(1<<n))
                best = max(len(s) for s in subsets if all((a*x+b*y)%k!=1 for x in s for y in s))
                self.assertEqual(row.get('answer'),best)
        row,e = solve_small(subset(5,'(a-b)%5!=1'))
        self.assertEqual((row['answer'],row['evidence']['proof']),(2,'independent'))
        self.assertIsNotNone(e.goals[0].question)
        row,_ = solve_small(subset(7,'a!=b'))
        self.assertEqual(row['answer'],0)

    def test_declines_nonlocal_and_fixed_size(self):
        v = subset(6,'a!=b')
        for case in [dict(v,term=v['term'].replace('1,6))','1,6),3)')),
                     subset(7,'card(S)<4'),subset(8,'b%(a-a)==0')]:
            r,_ = solve_small(case)
            self.assertEqual(r['status'],'no_candidate')
        r,_ = solve_small(subset(65,'a!=b'),40)
        self.assertEqual((r['paid'],r['status']),(40,'no_candidate'))

    def test_quotient_multiplicity_alignment_and_free_axes(self):
        rng = random.Random(865)
        for _ in range(14):
            lo = rng.randint(-4,1)
            k,b = rng.choice((2,3)),rng.choice((2,3))
            hi = lo+rng.randint(4,6)
            d = f'x,tuples(integers({lo},{hi}),integers(0,4),integers(-1,2)),'
            guard = f'(x[0]%{k})<=(x[1]%{b})'
            scores = [i%k-2*(j%b) for i,j,z in product(range(lo,hi+1),range(5),range(-1,3))
                      if i%k<=j%b]
            for op,fn in [('count',len),('total',sum),('minimum',min),('maximum',max),('exists',bool)]:
                body = '' if op in ('count','exists') else f'(x[0]%{k})-2*(x[1]%{b}),'
                r,_ = solve_small(mission(op+'('+d+body+guard+')'))
                self.assertEqual(r.get('answer'),fn(scores),r)
                self.assertIs(type(r['answer']),type(fn(scores)))
                self.assertEqual(r['evidence']['classes'][-1],1)

    def test_both_arguments_must_be_preserved(self):
        table = {(i,j):int(i==j) for i,j in product(range(4),repeat=2)}
        maps = [{x:x%2 for x in range(4)}]*2
        value,bad = quotient.project([((1,0),table)],maps,Meter(1000))
        self.assertIsNone(value)
        self.assertEqual(bad[1],(1,0))
        self.assertNotEqual(table[bad[2]],table[bad[3]])


class Persistent(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.db = Path(temp.name)/'state.db'
        self.path = self.db.with_suffix('.json')

    def job(self,width,k,research=18000,mode='hub',wrong=False):
        problem,answer = equal_classes(width,k)
        self.path.write_text(json.dumps(problem))
        with worker.Session(self.db) as s:
            before = s.status()['digest']
            r = s.process(self.path,200000,mode=mode,reference=-1 if wrong else answer,
                          details=True,research=research)
            if mode=='hub-frozen':
                self.assertEqual(before,s.status()['digest'])
            self.assertEqual(r['paid'],sum(r['report']['ledger'].values())+r['research']['work'])
            self.assertLessEqual(r['research']['work'],research)
            self.assertLessEqual(r['boundary']['submissions'],1)
            self.assertEqual(r['status'],'wrong' if wrong else 'solved')
            self.assertFalse(any(t['status']=='error' for t in r['report']['routes']))
            return r,r['hub']['goals'][0]['events'],s.read()[1]

    def test_openlab_reuse_and_disproof(self):
        r,events,state = self.job(6,2)
        key = next(x['method'] for x in events if x['phase']=='nominated')
        self.assertIn('open_vm',r['research']['discovery']['ledger'])
        index = Knowledge(state)
        self.assertEqual(index.resolve(index.find('quotient',key)),['%','$n',2])
        r,events,_ = self.job(8,2,mode='hub-frozen')
        self.assertEqual(next(x['method'] for x in events if x['phase']=='verified_label'),key)
        self.assertEqual(r['research']['work'],0)
        r,events,state = self.job(9,3)
        self.assertIn('counterexample',[e['phase'] for e in events])
        self.assertGreater(r['hub']['witnesses'],0)
        self.assertTrue(next(e for e in events if e['phase']=='nominated')['prior_proposed'])
        self.assertIsNone(Knowledge(state).find('quotient',key))
        r,events,state = self.job(11,3)
        self.assertEqual(next(Knowledge(state).methods('quotient')).uses,1)

    def test_rejection_cutoff_and_validation(self):
        _,_,state = self.job(6,2,wrong=True)
        self.assertNotIn('quotients',state)
        r,events,state = self.job(8,2,research=4)
        self.assertEqual(r['research']['work'],4)
        self.assertNotIn('nominated',[e['phase'] for e in events])
        self.assertFalse(list(Knowledge(state).methods('quotient')))
        _,_,state = self.job(8,2)
        before = state['quotients']
        _,_,state = self.job(9,3,wrong=True)
        self.assertEqual(before,state['quotients'])
        for bad in (dict(program=['request',2]),dict(uses=-1),dict(window=[[True,1]])):
            d = deepcopy(before)
            next(iter(d.values())).update(bad)
            with self.assertRaises(ValueError):
                quotient.validate(d)

    def test_compulsory_replay_gets_funded(self):
        self.job(8,2)
        problem,answer = equal_classes(14,2,6)
        problem['term'] = problem['term'].replace('x[','(x[').replace(']%2',']+1)%2')
        self.path.write_text(json.dumps(problem))
        with worker.Session(self.db) as s:
            row = s.process(self.path,200000,mode='hub-frozen',reference=answer,details=True)
        self.assertEqual((row['status'],row['route']),('solved','represent'))
        events = row['hub']['goals'][0]['events']
        self.assertIn('verified_label',[e['phase'] for e in events])
        self.assertEqual(next(e for e in events if e['phase']=='reserve')['replay'],15*14*14*3)
        self.assertLessEqual(row['paid'],200000)

    def test_expensive_misses_defer_and_reopen(self):
        for k in (2,3,2):
            self.job(6,k)
        for _ in range(3):
            r,events,_ = self.job(8,2)
            self.assertEqual(events[0]['decision'],'defer')
            self.assertEqual(r['research']['work'],0)
        r,events,_ = self.job(8,2)
        self.assertEqual(events[0]['decision'],'try')
        self.assertIn('verified_label',[e['phase'] for e in events])
