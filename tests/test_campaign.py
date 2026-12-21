"""Integration with the persistent RC worker, its checks and its controls."""
from copy import deepcopy
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

import questions_worker as worker
import hub
import hub_state as memory
from psolve.universal_discovery import Meter, Exhausted
from tests.test_full import mission
from tests.test_meta import trial
from tests.test_v2 import inverse


class Campaign(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name)/'rc.db'
        self.path = self.db.with_suffix('.json')

    def job(self, problem=None, ref=384, budget=8000, mode='hub', research=0):
        self.path.write_text(json.dumps(problem or trial(8)))
        with worker.Session(self.db) as s:
            r = s.process(self.path, budget, reference=ref, mode=mode, research=research,
                          details=True, remaining=64)
        bill = r['report']
        self.assertEqual(r['solve'], sum(bill['ledger'].values()))
        self.assertLessEqual(r['solve'], budget)
        self.assertLessEqual(r['research']['work'], research)
        self.assertEqual(r['paid'], r['solve']+r['research']['work'])
        self.assertLessEqual(r['boundary']['submissions'], 1)
        self.assertFalse(any(t['status']=='error' for t in bill['routes']))
        if mode.startswith('hub'):
            self.assertEqual(bill['hub']['work'], sum(bill['hub']['ledger'].values()))
        return r

    def test_handoff_freeze_and_rollback(self):
        r = self.job()
        self.assertEqual(r['status'], 'solved')
        receipt = r['report']['hub']
        self.assertEqual(receipt['folded'][0]['shared'], 2)
        self.assertTrue(receipt['folded'][0]['supplied'])
        with worker.Session(self.db) as s:
            before = s.status()['digest']
            s.generation('trained')
            catalog = memory.catalog(s.read()[1])
            self.assertEqual(catalog['summary']['supplied_rules'], 1)
            self.assertEqual(catalog['summary']['examples'], 2)
            self.assertNotIn('answer', json.dumps(catalog))
        frozen = self.job(mode='hub-frozen', research=2000)
        self.assertEqual(frozen['research']['work'], 0)
        self.assertEqual(frozen['report']['hub']['restored'], 2)
        self.assertTrue(frozen['report']['hub']['folded'][0]['reused'])
        with worker.Session(self.db) as s:
            self.assertEqual(s.status()['digest'], before)
        other = self.job(trial(9), 768, 16000)
        self.assertEqual(other['status'], 'solved')
        self.assertEqual(other['report']['hub']['restored'], 0)
        with worker.Session(self.db) as s:
            after = s.status()['digest']
            self.assertNotEqual(before, after)
            self.assertEqual(s.status()['inventory']['hub']['transferred_rules'], 0)
            s.generation('trained', True)
            self.assertEqual(s.status()['digest'], before)
            self.assertEqual(s.rollback()['digest'], after)

    def test_bad_grade_cannot_promote(self):
        r = self.job(ref=-1)
        self.assertTrue(r['rejected'])
        self.assertNotIn('rule', r['report']['hub'])
        with worker.Session(self.db) as s:
            self.assertNotIn('hub', s.read()[1])

    def test_small_caps_and_miss_window(self):
        for cap in (1, 25, 100, 500, 1100, 1500, 2200, 3000):
            self.job(budget=cap, mode='hub-frozen')
        decisions = [self.job()['report']['hub']['decisions'][0] for i in range(4)]
        self.assertEqual([d['samples'] for d in decisions], [0,1,2,3])
        self.assertEqual(decisions[0]['name'], 'meta')
        self.assertLess(decisions[-1]['cap'], decisions[0]['cap'])
        self.assertGreater(decisions[-1]['cap'], 0)

    def test_replay_guards_and_atomic_update(self):
        self.job()
        with worker.Session(self.db) as s:
            data = s.read()[1]['hub']
        key = next(iter(data['tasks']))
        damaged = deepcopy(data)
        damaged['tasks'][key]['order'][0] = 100
        for bad in (damaged, dict(data,version=True), dict(data,returns={'bad':[]})):
            with self.assertRaises(ValueError):
                memory.validate(bad)
        original = deepcopy(data)
        rows = data['tasks'][key]['examples']
        for row in rows:
            row[-1] = not row[-1]
        job = hub.Job()
        owner = job.arena.m = Meter(1)
        memory.restore(data, key, job, Meter(100))
        order = tuple(data['tasks'][key]['order'])
        r = hub.UnifiedCoordinator([hub.ProjectionPlugin(order)]).solve(trial(8), 8000, job=job)
        self.assertEqual(r['value'], 384)
        self.assertEqual(r['log'][0]['trace']['shared_examples'], 0)
        self.assertIs(job.arena.m, owner)
        snapshot = deepcopy(original)
        with self.assertRaises(Exhausted):
            memory.update(original, key, job, [], None, Meter(2+len(job.witnesses)))
        self.assertEqual(original, snapshot)

    def test_learning_across_modes(self):
        def run(p, mode):
            v = mission(f'total(i,integers(-1,n),(43*i**2)%{43*p})', n=100001)
            ref = sum(43*(i**2%p) for i in range(-1,100002))
            return self.job(v,ref,100000,mode,40000)
        first = run(7,'hub')
        key = first['research']['question_covered']
        second = run(11,'hub')
        self.assertEqual(second['route'], 'shape')
        self.assertEqual(second['research']['shape_verified_use'], key)
        self.assertEqual(run(13,'frozen')['route'], 'shape')
        with worker.Session(self.db) as s:
            catalog = memory.catalog(s.read()[1])
            self.assertTrue(any(r['id']==key and r['uses'] for r in catalog['rules']))
            self.assertIn(first['research']['question'], [n['id'] for n in catalog['questions']])

    def test_promotion_to_question_after_restart(self):
        item = dict(kind='apply', subject={'n':3}, name='unearned', args=[['get','n'],2])
        with worker.Session(self.db) as s:
            with self.assertRaises(ValueError):
                s.study(10000,mode='hub',ask=item)
        for i in (3,7,11,17):
            j = inverse(i,i+1)
            r = self.job(j['mission'], j['reference'], 1000000, research=100000)
            self.assertEqual(r['status'], 'solved')
        with worker.Session(self.db) as s:
            state = s.read()[1]
            name = state['vocabulary']['slots']['future lower bound/3']['name']
            self.assertIn(name, [r['id'] for r in memory.catalog(state)['rules']])
            item['name'] = name
            s.study(1,mode='hub',ask=item)
        with worker.Session(self.db) as s:
            r = s.study(10000,mode='hub',ask=item)
            self.assertEqual(r['node']['answer']['value'], 15)
            self.assertEqual(len(r['node']['needs']), 2)
            self.assertEqual(s.study(10000,mode='hub',ask=item)['paid'], 0)

    def test_inquiry_promote_reorder_quarantine(self):
        from tests.test_research import prefix
        first = self.job(prefix('x'), None, 100000, research=180000)
        self.assertEqual(first['status'], 'unsolved')
        key = first['research']['inquiry']['events'][-1]['method']
        second = self.job(prefix('x',731), sum((732-i)*i for i in range(1,732)), 100000)
        self.assertEqual(second['route'], 'inquiry')
        self.assertEqual(second['research']['verified_use'], key)
        third = self.job(prefix('x',713), -9, 100000)
        self.assertEqual(third['report']['routes'][0]['name'], 'inquiry')
        self.assertEqual(third['research']['quarantine'], key)
        with worker.Session(self.db) as s:
            catalog = memory.catalog(s.read()[1])
            self.assertTrue(next(r['disabled'] for r in catalog['rules'] if r['id']==key))

    def test_shared_probe_cannot_promote_a_guess(self):
        item = dict(kind='challenge', subject=mission('total(i,integers(1,n),i)',n=999),
                    sites=[65,66])
        with worker.Session(self.db) as s:
            r = s.study(600000,mode='hub',ask=item)
            self.assertEqual(r['paid'], sum(r['research']['ledger'].values()))
            self.assertEqual(r['node']['answer']['outcome'], 'survived_probes')
            key = r['node']['needs'][1]
            work = s.questions(key)['work']
        with worker.Session(self.db) as s:
            r = s.study(5000,mode='hub',ask=dict(item,program='$n'))
            self.assertEqual(r['node']['answer']['witness'], [65,65,2145])
            self.assertEqual(r['node']['needs'], [key])
            self.assertEqual(work,s.questions(key)['work'])
            catalog = memory.catalog(s.read()[1])
            self.assertFalse(catalog['rules'])
            self.assertIn('refuted', [c['outcome'] for c in catalog['certificates']])
            self.assertEqual(s.study(5000,mode='hub',ask=dict(item,sites=[999]))['node']['state'],
                             'blocked')
