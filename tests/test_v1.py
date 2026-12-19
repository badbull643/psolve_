"""V1 engine, boundary, durable knowledge and budget integration."""
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import json
import subprocess
import sys
import unittest

import v1
import adaptive
import continual

ROOT = Path(__file__).resolve().parents[1]


def power(d, hi=20000):
    mission = dict(schema='psolver-v185', kind='evaluate', parameters=dict(n=hi),
                   term='total(x,integers(1,n),'+'*'.join(['x']*d)+')')
    return dict(mission=mission, reference=sum(x**d for x in range(1, hi+1)))


class IntegratedV1(unittest.TestCase):
    def setUp(self):
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.db = Path(d.name)/'v1.db'
        self.path = self.db.with_suffix('.json')
        self.cmd = [sys.executable, str(ROOT/'solve.py'), 'v1', '--db', str(self.db)]

    def attempt(self, session, d, **kwargs):
        job = power(d)
        self.path.write_text(json.dumps(job['mission']))
        return session.process(self.path, 1_000_000, reference=job['reference'], **kwargs)

    def test_learning_survives_restart_and_rollback(self):
        with v1.Session(self.db) as s:
            a = self.attempt(s, 2, remaining=60, research=300000)
            self.assertEqual(a['research']['decision'], 'skip')
            first = s.status()['digest']
            b = self.attempt(s, 3, remaining=60, research=300000)
            self.assertEqual(b['research']['decision'], 'adopt')
            self.assertGreater(b['research']['projected_saving'], b['research']['work'])
            self.assertEqual(b['paid'], b['solve']+sum(b['research']['ledger'].values()))
        with v1.Session(self.db) as s:
            before = s.status()
            test = self.attempt(s, 4, mode='frozen')
            self.assertTrue(test['operations'][0]['policy'])
            self.assertFalse(test['operations'][0]['reused'])
            self.assertEqual(s.status()['digest'], before['digest'])
            self.assertEqual(s.rollback()['digest'], first)
            self.assertFalse(s.status()['can_rollback'])
            reused = self.attempt(s, 2, mode='frozen')
            self.assertTrue(reused['operations'][0]['reused'])
            self.assertEqual(reused['status'], 'solved')
            self.assertLess(reused['paid'], a['paid'])

    def test_failed_check_and_depleted_budget_cannot_teach(self):
        with v1.Session(self.db) as s:
            start = s.status()['digest']
            self.path.write_text(json.dumps(power(2)['mission']))
            r = s.process(self.path, 80000, reference=-97, research=10000, remaining=80)
            self.assertTrue(r['rejected'])
            self.assertFalse(r['operations'])
            self.assertEqual(r['boundary']['submissions'], 1)
            self.assertEqual(s.status()['digest'], start)
            self.assertNotIn('reference', json.dumps(s.status(1)))
            r = s.process(self.path, 10, reference=0)
            self.assertEqual((r['status'], r['paid']), ('unsolved', 10))
            self.assertEqual(s.status()['digest'], start)

    def test_failed_policy_is_quarantined_without_learning_a_new_recipe(self):
        with v1.Session(self.db) as s:
            for d in (2, 3):
                self.attempt(s, d, remaining=60, research=300000)
            before = s.status()
            self.assertTrue(before['inventory']['policies'])
            self.path.write_text(json.dumps(power(4)['mission']))
            r = s.process(self.path, 120000, reference=-1)
            self.assertEqual(r['action'], 'quarantine')
            self.assertEqual(r['boundary']['submissions'], 1)
            self.assertEqual(s.status()['inventory']['policies'], {})
            self.assertEqual(s.status()['inventory']['recipes'], before['inventory']['recipes'])
            self.assertEqual(s.rollback()['digest'], before['digest'])

    def test_transaction_and_validation(self):
        with v1.Session(self.db) as s:
            old = s.status()
            with patch.object(s, 'log', side_effect=RuntimeError):
                with self.assertRaises(RuntimeError):
                    self.attempt(s, 2)
            self.assertEqual(old, s.status())
            with s.db:
                s.db.execute("UPDATE versions SET digest='changed'")
            with self.assertRaises(ValueError):
                s.read()
        for bad in [dict(goal='run debit', site='feedback', code='answer'),
                    dict(goal='*', site='equations', code=1)]:
            with self.assertRaises(ValueError):
                adaptive.validate(bad)

    def test_no_speculation_and_no_promotion_on_exhaustion(self):
        with v1.Session(self.db) as s:
            self.attempt(s, 2)
            r = self.attempt(s, 3, research=300000, remaining=1)
            self.assertEqual(r['research']['decision'], 'skip')
            state = s.read()[1]
            study = continual.investigate(state, 60000, 100)
            self.assertEqual(study['decision'], 'budget')
            self.assertFalse(state['policies'])
            self.assertEqual(study['work'], 60000)

    def test_queue_stream_and_accounting(self):
        self.path.write_text('\n'.join(json.dumps(power(n)) for n in (2, 3)))
        raw = subprocess.check_output(self.cmd+['--queue', str(self.path), '--budget', '2000000'],
                                      cwd=ROOT/'tests', text=True)
        rows = [json.loads(r) for r in raw.splitlines()]
        self.assertTrue(all(r['status']=='solved' for r in rows))
        self.assertEqual(rows[-1]['remaining_budget'], 2000000-sum(r['paid'] for r in rows))
        out = subprocess.check_output(self.cmd+['--stream', '--budget', '1000000'],
                                      input='bad json\n'+json.dumps(power(2))+'\n', text=True)
        bad, good = map(json.loads, out.splitlines())
        self.assertEqual(bad['event'], 'invalid')
        self.assertTrue(good['operations'][0]['reused'])
        status = json.loads(subprocess.check_output(self.cmd+['--status', '--history', '2']))
        self.assertEqual(status['events'], 3)
        self.assertEqual(len(status['history']), 2)
        self.assertEqual(status['paid'], good['paid']+sum(r['paid'] for r in rows))

    def test_reserve_and_research_ceiling(self):
        with v1.Session(self.db) as s:
            b = v1.Budget(100000, 1_000_000, 50000)
            self.path.write_text(json.dumps(power(2)['mission']))
            first = b.run(s, self.path, 1, reference=power(2)['reference'])
            self.assertEqual(first['budget'], 50000)
            self.assertGreaterEqual(b.left, 50000)
            self.assertEqual(first['research']['work'], 0)
