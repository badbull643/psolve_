"""Reflective computation, falsification, independent grading, persistence and cost."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import open_worker
from openlab import lab, evolve, seed
from openlab.machine import VM, size, Fault
from tests.test_full import mission


class Open(unittest.TestCase):
    def test_computation_and_self_application(self):
        m = lab.Meter(5000)
        vm = VM(m,4000)
        self.assertEqual(vm.run(['while',0,['<','$acc',7],['+','$acc',1]],{}),7)
        # Manufacture then invoke a higher-order procedure from list data.
        p = ['run',['list','fold',['list','range',1,6],1,
                    ['quote',['*','$acc','$it']]],0]
        self.assertEqual(vm.run(p,{}),120)
        with self.assertRaises(Fault):
            vm.run(['while',1,1,0],{})
        self.assertEqual(m.paid,4000)

    def test_confinement(self):
        for p in (['import','os'],['request',0],['*',['quote','x'],9999],
                  ['range',0,2**100],['//',1,0],['map',['range',0,1000],
                  ['range',0,1000]],['run',['quote',['run','$self',1]],1]):
            with self.assertRaises(Fault):
                VM(lab.Meter(10000),8000).run(p,{'$self':p})
        with self.assertRaises(Fault):
            size([0]*4096)

    def test_falsify_and_represent(self):
        v = mission('total(i,integers(1,n),i//3)',n=9000)
        d = lab.initial()
        trial,kids = lab.attempt(v,d,600000)
        self.assertEqual(trial['answer'],sum(i//3 for i in range(1,9001)))
        self.assertEqual(trial['paid'],sum(trial['ledger'].values()))
        self.assertEqual(len(kids),2)
        # An emitted program maker runs on new inputs and can produce a
        # representation absent from the original menu.
        other = mission('total(i,integers(1,n),(i//3)//3)',n=7777)
        r,_ = lab.attempt(other,d,200000,agent=kids[0])
        self.assertEqual(r['answer'],sum(i//9 for i in range(1,7778)))
        self.assertEqual(r['evidence']['coordinate'],['//',['//','$n',3],3])
        self.assertEqual(lab.attempt(other,d,200000)[0]['status'],'no_candidate')
        delayed = mission('total(i,integers(1,n),if_(i>15,2,1))',n=10000)
        r,_ = lab.attempt(delayed,d,130000)
        self.assertTrue(r['evidence']['witnesses'])
        self.assertNotIn('answer',r)

    def test_world_and_invented_subobjective(self):
        w = lab.World(mission('total(i,integers(1,n),i*3)',n=99),lab.Meter(100000))
        l = lab.Lab(w,lab.initial(),seed.seed(),{})
        self.assertEqual(l.request(['world',[[99,4],[3,2]]]),20)
        for i in range(1,8):
            l.request(['probe',i])
        program = l.request(['induce',[1,'$n'],[4*x-1 for x in l.xs]])
        self.assertEqual(l.value(program,13),51)
        self.assertIsNone(l.hit)

    def test_fault_cannot_win_by_stopping_and_bad_grade_quarantines(self):
        with TemporaryDirectory() as folder:
            path,db = Path(folder)/'v.json',Path(folder)/'db'
            path.write_text(json.dumps(mission('total(i,integers(1,n),i//3)',n=9999)))
            with open_worker.Session(db) as worker:
                row = worker.process(path,500000,reference=sum(i//3 for i in range(1,10000)),
                                     research=1550000,details=True)
                self.assertEqual(row['route'],'open')
                for trial in row['research']['open']['trials']:
                    for x in trial['results']:
                        self.assertFalse(x['survived'] and x['fault'])
                self.assertEqual(row['paid'],row['solve']+row['research']['work'])
                state = worker.status()
                self.assertTrue(state['inventory']['open']['book'])
            with open_worker.Session(db) as worker:
                row = worker.process(path,500000,reference=-1,mode='frozen')
                self.assertEqual(row['status'],'wrong')
                self.assertEqual(worker.status()['digest'],state['digest'])
                row = worker.process(path,500000,reference=-1,mode='full')
                self.assertTrue(row['research']['open_quarantine'])
                self.assertEqual(row['boundary']['submissions'],1)
                self.assertEqual(worker.rollback()['digest'],state['digest'])

    def test_cap_and_exhaustion(self):
        v = mission('total(i,integers(1,n),i)',n=101)
        for budget in (0,1,30,500,3000):
            r,_ = lab.attempt(v,lab.initial(),budget)
            self.assertLessEqual(r['paid'],budget)
            self.assertEqual(r['paid'],sum(r['ledger'].values()))
        t,k = lab.attempt(v,lab.initial(),400000)
        d = lab.initial()
        e = evolve.study(d,v,t,k,1500)
        self.assertEqual(e['work'],1500)
        self.assertEqual(e['decision'],'retain')
        lab.check(d)

    def test_far_scale_and_competing_agents(self):
        d = lab.initial()
        v = mission('total(i,integers(1,n),if_(i>112,i-112,0))',n=12345)
        r,_ = lab.compete(v,d,200000,'frozen')
        self.assertEqual(r['status'],'no_candidate')
        self.assertTrue(any(w[0]>112 for w in r['evidence']['witnesses']))
        d['agent'] = ['while',1,1,1]
        v = mission('total(i,integers(1,n),i*i)',n=1000)
        r,_ = lab.compete(v,d,200000,'frozen')
        self.assertEqual(r['answer'],333833500)
        self.assertEqual(r['paid'],sum(r['ledger'].values()))
        self.assertLessEqual(r['paid'],200000)
        self.assertIn('earlier',r['evidence'])

    def test_selection_veto(self):
        d = lab.initial()
        v = mission('total(i,integers(1,n),i)',n=1001)
        t,_ = lab.attempt(v,d,500000)
        # A cheap, broken competitor must remain ineligible.
        r = evolve.study(d,v,t,[['bad']],1800000)
        self.assertTrue(r['trials'][1]['veto'])
        self.assertNotEqual(d['agent'],['bad'])
