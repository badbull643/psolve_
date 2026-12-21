"""Cross-engine discovery, honest bills, resumed proofs and transfer checks."""
from dataclasses import replace
from itertools import product
import json
from pathlib import Path
import random
from tempfile import TemporaryDirectory
import unittest

import questions_worker as worker
import hub
import represent
from goals import Exchange
from method_index import Knowledge
from inquiry.spaces import statement
from psolve.base_objects import Arena
from psolve.universal_discovery import Meter
from tests.test_full import mission
from tests.test_repairs import graph_case, graph_oracle

ROOT = Path(__file__).resolve().parents[1]
FIRST = json.loads((ROOT/'harness/questions/same-job.json').read_text())
NEXT = json.loads((ROOT/'harness/questions/later-job.json').read_text())


def solve_small(v,cap=180000):
    m = Meter(20000)
    t = statement(Arena(m),v)
    e = Exchange({},False,0,hub.Job())
    row = represent.attempt(dict(task=t,task_digest='e'*64),e,cap)
    assert sum(row['ledger'].values())==row['paid']<=cap
    return row,e


class Representations(unittest.TestCase):
    def test_exact_counts_and_objectives(self):
        rng = random.Random(801)
        for n in range(2,7):
            for _ in range(14):
                weights = [rng.randrange(-5,7) for _ in range(n)]
                terms,tests = [],[]
                for i in range(n-1):
                    a,b = rng.sample(range(n),2)
                    u,v = rng.randrange(2),rng.randrange(2)
                    terms.append(f'(x[{a}]!={u} or x[{b}]!={v})')
                    tests.append((a,b,u,v))
                legal = [x for x in product((0,1),repeat=n)
                         if all(x[a]!=u or x[b]!=v for a,b,u,v in tests)]
                costs = [7+sum(a*b for a,b in zip(weights,x)) for x in legal]
                common = f'x,sequences(integers(0,1),{n}),'
                guard = ' and '.join(terms)
                body = '7+'+'+'.join(f'({w})*x[{i}]' for i,w in enumerate(weights))
                c,e = solve_small(mission('count('+common+guard+')'))
                self.assertEqual(c['answer'],len(legal))
                if legal:
                    for op,select in [('maximum',max),('minimum',min)]:
                        r,_ = solve_small(mission(op+'('+common+body+','+guard+')'))
                        self.assertEqual(r.get('answer'),select(costs),r)

    def test_empty_contradictory_and_disconnected(self):
        v = mission('count(x,sequences(integers(0,1),8),x[1]==x[2] and x[1]!=x[2])')
        self.assertEqual(solve_small(v)[0]['answer'],0)
        pairs = ' and '.join(f'x[{i}]+x[{i+1}]<=1' for i in range(0,40,2))
        r,e = solve_small(mission('count(x,sequences(integers(0,1),42),'+pairs+')'))
        self.assertEqual(r['answer'],4*3**20)
        self.assertEqual(e.goals[0].events[-1]['components'],20)
        self.assertTrue(len(e.job.witnesses))

    def test_unsupported_and_cutoff_have_no_answer(self):
        for v in ['maximum(x,sequences(integers(0,1),4),x[0]*x[1],x[0]!=x[1])',
                  'count(x,tuples(integers(0,1),integers(0,2)),x[0]!=x[1])',
                  'minimum(x,sequences(integers(0,1),2),x[0],x[1]==1 and x[1]==0)']:
            r,_ = solve_small(mission(v))
            self.assertEqual(r['status'],'no_candidate')
            self.assertNotIn('answer',r)
        v = mission('count(x,sequences(integers(0,1),12),x[1]==x[2])')
        for cap in (1,5,12,25):
            r,_ = solve_small(v,cap)
            self.assertNotIn('answer',r)

    def test_optimality_check_rejects_feasible_inferior_set(self):
        s = dict(weights=[1,4],edges=[[0,1]])
        from inquiry.spaces import Decline
        with self.assertRaises(Decline):
            represent.verify_graph(s,dict(value=1,chosen=[0]),Meter(200))


class Live(unittest.TestCase):
    def setUp(self):
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.db = Path(d.name)/'job.db'
        self.path = self.db.with_suffix('.json')

    def job(self,v,ref,mode='hub',study=18000,cap=20000):
        self.path.write_text(json.dumps(v))
        with worker.Session(self.db) as s:
            r = s.process(self.path,cap,mode=mode,reference=ref,research=study,details=True)
        self.assertEqual(r['solve'],sum(r['report']['ledger'].values()))
        self.assertEqual(r['paid'],r['solve']+r['research']['work'])
        self.assertLessEqual(r['solve'],cap)
        self.assertLessEqual(r['research']['work'],study)
        self.assertLessEqual(r['boundary']['submissions'],1)
        self.assertFalse(any(t['status']=='error' for t in r['report']['routes']))
        return r

    def test_in_job_construction_and_frozen_transfer(self):
        r = self.job(FIRST,12406779)
        self.assertEqual(r['status'],'solved')
        self.assertEqual(r['route'],'shape')
        d = r['research']['discovery']
        self.assertEqual(d['work'],sum(d['ledger'].values()))
        self.assertEqual(r['research']['ledger']['discovery'],d['work'])
        ev = r['report']['routes'][0]['evidence']
        self.assertTrue(ev['discovered'])
        self.assertEqual(ev['method'],d['question_covered'])
        with worker.Session(self.db) as s:
            before = s.status()['digest']
            self.assertEqual(s.questions(d['question'])['state'],'answered')
            self.assertEqual(s.workspace()['recent_goals'][0]['events'][-1]['result'],'pass')
            lib = Knowledge(s.read()[1])
            method = lib.find('shape',ev['method'])
            self.assertTrue(lib.resolve(method))
            with self.assertRaises(ValueError):
                lib.resolve(replace(method,contract='other'))
        later = self.job(NEXT,43057616,'hub-frozen')
        self.assertEqual(later['status'],'solved')
        self.assertEqual(later['report']['routes'][0]['evidence']['method'],method.id)
        self.assertEqual(later['research']['work'],0)
        with worker.Session(self.db) as s:
            self.assertEqual(before,s.status()['digest'])

    def test_exhausted_research_resumes(self):
        a = self.job(FIRST,12406779,study=900)
        self.assertEqual(a['research']['work'],900)
        k = a['research']['question']
        with worker.Session(self.db) as s:
            self.assertEqual(s.questions(k)['state'],'paused')
        b = self.job(FIRST,12406779)
        self.assertEqual(b['status'],'solved')
        self.assertEqual(b['research']['question'],k)
        self.assertEqual(b['hub']['goals'][0]['events'][1]['previous'],'paused')

    def test_wrong_grade_does_not_teach(self):
        r = self.job(FIRST,-1)
        self.assertTrue(r['rejected'])
        self.assertGreater(r['research']['work'],0)
        with worker.Session(self.db) as s:
            self.assertFalse(s.questions())
            self.assertFalse(s.workspace()['methods'])
        bad = self.job(mission('count(x,sequences(integers(0,1),8),x[0]!=x[1])'),-1)
        self.assertTrue(bad['rejected'])
        with worker.Session(self.db) as s:
            self.assertNotIn('relations',s.read()[1])

    def test_transfer_relations_and_recheck_tamper(self):
        def v(i,j):
            return mission(f'count(x,sequences(integers(0,1),9),x[{i}]!=x[{j}])')
        self.assertEqual(self.job(v(0,1),256)['route'],'represent')
        with worker.Session(self.db) as s:
            revision,data,h = s.read()
            self.assertTrue(Knowledge(data).find('relation',next(iter(data['relations']))))
            s.generation('trained')
        r = self.job(v(6,3),256,'hub-frozen')
        self.assertEqual(r['hub']['goals'][0]['events'][-2]['reused'],1)
        with worker.Session(self.db) as s:
            self.assertEqual(s.status()['digest'],h)
            next(iter(data['relations'].values()))['equations'] = []
            with s.db:
                s.save_live(revision,data,h)
        r = self.job(v(4,8),256)
        self.assertEqual(r['status'],'solved')
        self.assertEqual(r['hub']['goals'][0]['events'][-2]['rejected'],1)
        with worker.Session(self.db) as s:
            s.generation('trained',True)
            self.assertEqual(s.status()['digest'],h)

    def test_clashing_orientations_and_shared_subgoals(self):
        v = mission('maximum(x,sequences(integers(0,1),4),3*x[0]+5*x[1]+4*x[2]+2*x[3],'
                    'x[0]+x[1]<=1 and x[2]<=x[1] and x[3]+x[2]<=1)')
        r = self.job(v,9)
        self.assertEqual(r['status'],'solved')
        self.assertEqual(r['route'],'represent')
        phases = [t['phase'] for t in r['hub']['goals'][0]['events']]
        self.assertIn('split',phases)
        self.assertEqual(phases.count('verified_branch'),2)
        r = self.job(v,9,'hub-frozen')
        self.assertTrue(all(t['previous']=='answered' for t in r['hub']['goals'][0]['events']
                            if t['phase']=='question'))

    def test_graph_frontier_and_restart(self):
        subject = graph_case('sparse',1)
        q = dict(kind='independent',subject=subject)
        with worker.Session(self.db) as s:
            first = s.study(500,mode='hub',ask=q)
            self.assertGreater(first['node']['frontier']['next'],0)
            self.assertNotIn('answer',first['node'])
        with worker.Session(self.db) as s:
            s.study(900,mode='hub')
            node = s.questions(first['key'])
            self.assertEqual(node['answer']['value'],graph_oracle(subject))
            self.assertNotIn('frontier',node)
            self.assertEqual(node['attempts'],2)
