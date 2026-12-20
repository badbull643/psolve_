"""Integration, cost, evidence and limits of recursive inquiry."""
import json
from pathlib import Path
import tempfile
import unittest

import questions_worker as worker
import rc_worker
from questions import graph, scientist
from shape import learn, kernel
from tests.test_full import mission
from tests.test_meta import trial


def parity():
    return dict(kind='decision',subject='which switch is out of step?',
                rows=[dict(x=[a,b],allow=[a^b]) for a in range(2) for b in range(2)])


class Questions(unittest.TestCase):
    def setUp(self):
        self.g=graph.Graph(graph.initial(),learn.initial(),'full')

    def ask(self,item,cap=80000):
        g=self.g
        k=g.add(graph.ask_spec(item),True)
        r=g.run(cap)
        self.assertEqual(r['work'],sum(r['ledger'].values()))
        self.assertLessEqual(r['work'],cap)
        graph.check(g.d)
        return g.nodes[k]

    def test_group_obstruction(self):
        rows=[dict(x=[9],allow=a) for a in [[1,2],[2,3],[1,3],[1,2,3]]]
        n=self.ask(dict(kind='decision',subject='assign a room',rows=rows))
        self.assertTrue(n['answer']['impossible'])
        self.assertEqual(n['answer']['witness'],[0,1,2])

    def test_new_observation(self):
        simple=self.ask(dict(parity(),elementary=False))
        composed=self.ask(parity())
        self.assertEqual(simple['answer']['depth'],2)
        self.assertEqual(composed['answer']['depth'],1)
        self.assertIn('=',composed['answer']['program'][1][1])
        same=self.ask(dict(parity(),subject='unrelated'))
        self.assertEqual(same['needs'],composed['needs'])

    def test_reuse_exact_and_lazy(self):
        half=['div',['get','x'],2]
        n=self.ask(dict(kind='compute',subject={'x':1},expr=['add',half,half]))
        self.assertEqual(n['answer']['value'],1)
        self.assertEqual(len(n['needs']),1)
        self.assertEqual(self.g.nodes[n['needs'][0]]['answer']['value'],[1,2])
        q=self.ask(dict(kind='compute',subject=[],expr=['and',False,['div',1,0]]))
        self.assertEqual(q['answer'],dict(value=False,skipped=1))
        bad=self.ask(dict(kind='compute',subject=[],expr=['mul',1,['div',1,0]]))
        self.assertEqual(bad['state'],'blocked')
        self.assertNotIn('answer',bad)

    def test_recursive_vm_on_its_own_data(self):
        program=['if',['islist','$subject'],
                 ['fold','$subject',0,['+','$acc',['request',['list','inspect','$it','$self']]]],
                 '$subject']
        n=self.ask(dict(kind='inspect',subject=[2,[3,4],[3,4]],program=program))
        self.assertEqual(n['answer']['value'],16)
        self.assertEqual(len(n['needs']),2)
        bad=self.ask(dict(kind='inspect',subject=1,
                      program=['request',['list','inspect','$subject','$self']]))
        self.assertEqual(bad['state'],'blocked')
        self.assertIn('cycle',bad['reason'])

    def test_vm_can_request_decision_or_expression(self):
        p=['request',['quote',['decision','two cases',[[[0],[1]],[[1],[2]]]]]]
        n=self.ask(dict(kind='inspect',subject=[],program=p))
        self.assertEqual(n['answer']['value'][0],'if')
        msg=['compute',['mul',['get',0],2]]
        n=self.ask(dict(kind='inspect',subject=[3],program=['request',['quote',msg]]))
        self.assertEqual(n['answer']['value'],6)

    def test_limits_and_validation(self):
        for bad in (dict(kind='cover',subject=[]),dict(kind='decision',subject='',rows=[])):
            with self.assertRaises(ValueError):
                graph.ask_spec(bad)
        n=self.ask(parity(),2)
        self.assertEqual(n['state'],'paused')
        self.assertEqual(self.ask(parity())['state'],'answered')
        n['spec']['subject']='mutated'
        with self.assertRaises(ValueError):
            graph.check(self.g.d)

    def test_recheck_aliases_before_partition(self):
        for degree,site,lo,n,k,p in [(2,1,1,85731,58,23),(3,2,0,71618,60,13)]:
            v=mission(f'total(i,integers({lo},n),({k}*i**{degree})%{k*p})',n=n)
            # Position alone would stop at a false repeat after the origin shifts.
            program=scientist.instruction([site],degree)
            row=kernel.attempt(v,program,6000)
            self.assertEqual(row['answer'],sum(k*(i**degree%p) for i in range(lo,n+1)))
            self.assertEqual(row['evidence']['questions'][0]['action'],['stride',p])
            self.assertEqual(row['evidence']['splits'],1)

    def test_queue_priority(self):
        g=self.g
        a,b=[g.add(graph.ask_spec(x),True) for x in
             [parity(),dict(kind='compute',subject=[],expr=8)]]
        g.d['stats']['compute']=dict(work=50,released=5,closed=6)
        self.assertEqual(g.run(2)['events'][0]['key'],b)
        g.mode='recursive'
        self.assertEqual(g.run(2)['events'][0]['key'],a)


class Live(unittest.TestCase):
    def setUp(self):
        tmp=tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db=Path(tmp.name)/'rc.db'
        self.path=self.db.with_suffix('.json')

    def job(self,degree,p,mode='full',research=40000,wrong=False):
        start=1-degree
        v=mission(f'total(i,integers({start},n),(43*i**{degree})%{43*p})',n=100001)
        ref=sum(43*(i**degree%p) for i in range(start,100002))
        self.path.write_text(json.dumps(v))
        with worker.Session(self.db) as s:
            row=s.process(self.path,100000,reference=-1 if wrong else ref,
                          research=research,details=True,mode=mode)
        self.assertEqual(row['solve'],sum(row['report']['ledger'].values()))
        self.assertLessEqual(row['research']['work'],research)
        self.assertLessEqual(row['boundary']['submissions'],1)
        return row

    def test_two_prospective_changes_and_checked_reuse(self):
        for degree,ps in [(2,[7,11,13,17]),(3,[7,13,19,31])]:
            self.job(degree,ps[0])
            self.job(degree,ps[1])
            row=self.job(degree,ps[2])
            key=row['research']['question_covered']
            later=self.job(degree,ps[3])
            self.assertEqual(later['research']['shape_verified_use'],key)
            with worker.Session(self.db) as s:
                state=s.read()[1]
                q=state['questions']
                self.assertEqual(q['generation'],degree-1)
                self.assertGreater(q['uses'],0)
                self.assertEqual(state['shape']['methods'][key]['question_generation'],degree-1)
                change=q['history'][-1]
                self.assertTrue(change['child']['covered'])
                self.assertLess(change['child']['work'],change['parent']['work'])
                self.assertNotIn(change['task'],q['controller']['sources'])
                self.assertNotIn('reference',json.dumps(q))
        result=self.job(3,37,wrong=True)
        self.assertIn('shape_quarantine',result['research'])
        self.assertNotIn('questions',result['research'])

    def test_study_after_restart(self):
        k=self.job(2,7,research=0)['research']['question']
        with worker.Session(self.db) as s:
            self.assertEqual(s.questions(k)['state'],'ready')
            before=s.status()['digest']
            s.generation('before')
            self.assertLessEqual(s.study(7)['paid'],7)
        with worker.Session(self.db) as s:
            r=s.study(70000,rounds=4)
            self.assertEqual(r['paid'],sum(r['research']['ledger'].values()))
            self.assertEqual(s.questions(k)['state'],'answered')
            self.assertTrue(r['research']['generated'])
            self.assertIn('audit',[n['kind'] for n in s.questions()])
            self.assertFalse(s.read()[1]['shape']['pending'])
            after=s.status()['digest']
            s.generation('before',True)
            self.assertEqual(before,s.status()['digest'])
            self.assertEqual(after,s.rollback()['digest'])
        self.assertEqual(self.job(2,11,'frozen')['route'],'shape')
        with worker.Session(self.db) as s:
            self.assertEqual(after,s.status()['digest'])

    def test_ask_about_policy_and_mask(self):
        with worker.Session(self.db) as s:
            p=dict(kind='inspect',subject_from='controller',program=['len','$subject'])
            self.assertEqual(s.study(1000,ask=p)['node']['answer']['value'],1)
            s.study(10000,ask=parity())
            r=s.study(50000,rounds=4)
            self.assertEqual(len(r['research']['generated']),2)
            for k in r['research']['generated']:
                self.assertTrue(s.questions(k)['answer']['necessary'])

    def test_controls_and_legacy(self):
        with rc_worker.Session(self.db) as s:
            self.assertNotIn('questions',s.read()[1])
        for mode in ('frozen','memory','direct','off'):
            self.assertNotIn('questions',self.job(2,7,mode)['research'])
        self.path.write_text(json.dumps(trial(8)))
        with worker.Session(self.db) as s:
            self.assertEqual(s.process(self.path,100000,reference=384)['status'],'solved')
        result=self.job(2,7,'fixed-questions')
        with worker.Session(self.db) as s:
            self.assertEqual(s.questions(result['research']['question'])['state'],'blocked')
        self.assertIn('shape',result['research'])
