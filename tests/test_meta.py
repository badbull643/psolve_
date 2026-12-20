"""Separate correctness of the fold executor from discovery of useful programs."""
from itertools import permutations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import random
import unittest

import meta_worker
from inquiry import lab
from inquiry.spaces import Decline
from meta import check, induce, program, runtime
from tests.test_full import mission


def trial(n=9):
    return mission('count(x,sequences(integers(1,3),n),'+
                   ' and '.join(f'x[0]!=x[{i}]' for i in range(1,n))+')',n=n)


def task(v):
    a = lab.B.Arena(lab.Meter(2_000_000))
    t = lab.statement(a,v)
    return check.Task(t,a.m),lab.identity(a,t)


class Meta(unittest.TestCase):
    def test_all_permutations_against_exhaustive_interpreter(self):
        rng = random.Random(713)
        for _ in range(8):
            b = rng.randint(-2,2)
            domain = 'tuples(integers(-1,1),integers(0,2),integers(1,2),integers(1,3))'
            legal = [(i,j,k,l) for i,j,k,l in product(range(-1,2),range(3),range(1,3),range(1,4))
                     if i+j>=b and j!=k]
            guard = 'x[0]+x[1]>=b and x[1]!=x[2]'
            for op,body,expected in (
                ('count','',len(legal)),
                ('exists','',bool(legal)),
                ('total','(x[0]-x[2])*x[1],',sum((i-k)*j for i,j,k,l in legal)),
                ('minimum','x[1]+x[0]*x[2],',min(j+i*k for i,j,k,l in legal)),
                ('maximum','x[1]+x[0]*x[2],',max(j+i*k for i,j,k,l in legal))):
                t,_ = task(mission(f'{op}(x,{domain},{body}{guard})',b=b))
                for order in permutations(range(4)):
                    ans,_ = t.execute(order,lab.Meter(100000))
                    self.assertIs(type(ans),type(expected))
                    self.assertEqual(ans,expected)

    def test_empty_extrema_and_invalid_plans(self):
        t,_ = task(mission('minimum(x,sequences(integers(1,2),3),x[0],x[0]>4)'))
        for order in ([0,1,2],[0,0,1],[2,1],[False,1,2]):
            with self.assertRaises(Decline):
                t.execute(order,lab.Meter(4000))
        v = mission('count(x,sequences(integers(0,2),3),x[x[0]]==2)')
        r = runtime.attempt(v,induce.initial(),5000,'fixed')
        self.assertEqual(r['status'],'no_candidate')

    def test_procedure_is_executable_and_independent_of_values(self):
        d = induce.initial()
        v = trial()
        _,key = task(v)
        receipt = induce.train(d,v,key,1_000_000)
        self.assertEqual(receipt['events'][-1]['action'],'promote')
        self.assertEqual(receipt['work'],sum(receipt['ledger'].values()))
        queries = [e for e in receipt['events'] if e['action']=='ask']
        self.assertGreater(len(queries),1)
        self.assertFalse('reference' in json.dumps(d))
        q = trial(8)
        r = runtime.attempt(q,d,100000,'frozen')
        q['term'] = q['term'].replace('!=','==')
        other = runtime.attempt(q,d,100000,'frozen')
        self.assertEqual(r['evidence']['order'],other['evidence']['order'])
        self.assertEqual(r['answer'],3*(2**7))
        self.assertEqual(other['answer'],3)
        self.assertTrue(r['evidence']['new_task'])
        self.assertEqual(r['paid'],sum(r['ledger'].values()))
        before = json.dumps(d)
        induce.train(d,q,task(q)[1],12)
        self.assertEqual(json.dumps(d),before)

    def test_procedure_edit_and_malformed_storage(self):
        a = lab.B.Arena(lab.Meter(100000))
        q = a.call('size',a.call('cover',a.call('touch',a.call('here'))))
        g = a.call('hypothesis',q)
        proc = a.call('swap',g)
        program.validate(proc)
        events = []
        p,_,_ = program.generate(a,proc,program.World.create(task(trial(5))[0]),events)
        self.assertEqual(p.op,'volume')
        self.assertTrue(events[0]['rewrite'])
        for invalid in (q, a.call('hypothesis',g), a.call('unknown'), a.call('compare',g,g,q)):
            with self.assertRaises(Decline):
                program.validate(invalid)

    def test_session_restart_freeze_rollback_and_charges(self):
        with TemporaryDirectory() as loc:
            path = Path(loc)/'input.json'
            db = Path(loc)/'test.db'
            path.write_text(json.dumps(trial()))
            with meta_worker.Session(db) as s:
                original = s.status()['digest']
                r = s.process(path,1_000_000,research=1_000_000,reference=3*2**8,details=True)
                self.assertEqual(r['boundary']['submissions'],1)
                self.assertIn('meta',r['research'])
                self.assertEqual(s.status()['paid'],r['paid'])
                changed = s.status()['digest']
                self.assertNotEqual(original,changed)
            path.write_text(json.dumps(trial(10)))
            with meta_worker.Session(db) as s:
                r = s.process(path,1_000_000,mode='frozen',reference=3*2**9,details=True)
                self.assertEqual(r['route'],'meta')
                self.assertEqual(s.status()['digest'],changed)
                self.assertEqual(r['research']['work'],0)
                self.assertEqual(s.rollback()['digest'],original)

    def test_fallback_to_current_engine(self):
        with TemporaryDirectory() as loc:
            path = Path(loc)/'s.json'
            path.write_text(json.dumps(mission('76+35*58')))
            with meta_worker.Session(Path(loc)/'db') as s:
                r = s.process(path,100_000,reference=2106,mode='full',details=True)
                self.assertEqual(r['status'],'solved')
                self.assertNotEqual(r['route'],'meta')
                self.assertEqual(sum(r['report']['ledger'].values()),r['solve'])
                self.assertEqual(r['boundary']['submissions'],1)
