"""Cost-aware search through the persistent V1 interface."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest

import v1
import search_budget as B
from tests.test_v1 import power
from harness.v1.generations import jobs
from harness.v1.recursive import audit, audit_prices


class Prices(unittest.TestCase):
    def test_depth_changes_with_returns_horizon_and_available_credit(self):
        def action(uses, pairs, history=(), cap=100000):
            return B.plan(history, 1000, uses, pairs, cap)['action']
        self.assertEqual(action(20, 0), 'skip')
        self.assertEqual(action(22, 0), 'focus')
        self.assertEqual(action(32, 0), 'broad')
        self.assertEqual(action(32, 10), 'full')
        self.assertEqual(action(32, 10, cap=5000), 'focus')
        self.assertEqual(action(32, 10, cap=4999), 'skip')
        failed = dict(action='full', cost=30000, rule=0, search=0)
        self.assertEqual(action(32, 10, [failed]), 'broad')
        # An earlier successful broad search makes extra proposals affordable.
        good = dict(action='broad', cost=4000, rule=600, search=0)
        self.assertEqual(action(20, 0, [good]), 'broad')

    def test_corrupt_returns_rejected(self):
        goal = B.GOALS[0]
        row = dict(action='focus', cost=23, rule=12, search=0)
        for bad in ([], {'unknown': []}, {goal: [row]*(B.WINDOW+1)},
                    {goal: [dict(row, cost=-1)]}, {goal: [dict(row, rule=True)]}):
            state = v1.continual.initial()
            state['improver'] = dict(v1.evolution.initial(), returns=bad)
            with self.assertRaises(ValueError):
                v1.decode(*v1.encode(state))


class SelectiveWorker(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name)/'engine.db'
        self.path = self.db.with_suffix('.json')
        self.queue = list(jobs())

    def job(self, i, horizon=64, cap=1000000, mode='selective'):
        job = self.queue[i]
        self.path.write_text(json.dumps(job['mission']))
        with v1.Session(self.db) as s:
            return s.process(self.path, 1000000, reference=job['reference'],
                             remaining=horizon, research=cap, mode=mode)

    def test_learned_skip_and_successor_use_across_restarts(self):
        rows = [self.job(i) for i in range(16)]
        with v1.Session(self.db) as s:
            run = dict(rows=rows, status=s.status())
        trace = audit(run)
        self.assertEqual(trace['sources'], [0, 1, 1, 2])
        decisions = audit_prices(run, True, 64)
        self.assertEqual(decisions[-1], dict(index=15, action='skip', prior='full'))
        self.assertTrue(rows[-1]['research']['work'])
        rows[-1]['research']['plan']['action'] = 'full'
        with self.assertRaisesRegex(ValueError, 'wrong price'):
            audit_prices(run, True, 64)

    def test_exhaustion_is_charged_and_undo_restores_prices(self):
        self.job(0, cap=0)
        with v1.Session(self.db) as s:
            before = s.status()
        study = self.job(1, cap=15000)['research']
        self.assertEqual(study['decision'], 'budget')
        self.assertEqual(study['work'], 15000)
        self.assertEqual(sum(study['ledger'].values()), study['work'])
        self.assertEqual(study['return_observation']['rule'], 0)
        self.assertEqual(study['return_observation']['search'], 0)
        with v1.Session(self.db) as s:
            inventory = s.status()['inventory']
            self.assertEqual(inventory['improver']['generation'], 0)
            self.assertFalse(inventory['policies'])
            self.assertEqual(inventory['search_returns'][study['goal']], [study['return_observation']])
            self.assertEqual(s.rollback()['digest'], before['digest'])

    def test_affordable_broad_search_deploys_only_the_verified_winner(self):
        self.queue = [power(i) for i in (2, 3, 4)]
        rows = [self.job(i, horizon=42, cap=135000) for i in range(3)]
        study = rows[1]['research']
        self.assertEqual(study['plan']['action'], 'broad')
        self.assertEqual(study['decision'], 'adopt')
        self.assertGreater(study['return_observation']['rule'], 0)
        self.assertEqual(study['adopted_policy'], rows[2]['operations'][0]['policy'])
        with v1.Session(self.db) as s:
            audit_prices(dict(rows=rows, status=s.status()), True, 42)

    def test_focus_does_less_work_and_static_does_not_update(self):
        self.job(0, mode='selective-static')
        study = self.job(1, horizon=22, mode='selective-static')['research']
        self.assertEqual(study['plan']['action'], 'focus')
        edits = study['practice']['proposals']
        self.assertEqual(len(edits), len({e['site'] for e in edits}))
        self.assertNotIn('successors', study)
        self.assertNotIn('checked_fit', study)
        with v1.Session(self.db) as s:
            self.assertEqual(s.status()['inventory']['search_returns'], {})
            s.rollback()
        broad = self.job(1, horizon=32)['research']
        self.assertEqual(broad['plan']['action'], 'broad')
        self.assertGreater(len(broad['practice']['proposals']), len(edits))
        self.assertGreater(broad['work'], study['work'])
