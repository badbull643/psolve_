"""Fresh-pair retry scheduling, metering, persistence and adoption."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest

import v1
import evolution as E
import search_budget as B
from harness.v1.recursive import audit, audit_prices, recurring


class RetrySchedule(unittest.TestCase):
    def test_evidence_and_budget_gate(self):
        failed = dict(action='full', cost=120000, rule=0, search=0)
        choice = B.plan([failed], 1000, 3, 12, 99971)
        self.assertEqual(choice['action'], 'skip')
        review = B.review(choice, {}, 100000)
        self.assertFalse(review['due'])
        self.assertEqual(review['limit'], 37500)
        waiting = dict(full=B.next_interval(review, False, True))
        self.assertTrue(B.review(choice, waiting, 100000)['due'])
        self.assertFalse(B.review(choice, waiting, 100000, promising=True)['due'])
        # No retry when the original forecast is also negative, when the
        # regular planner already wants to search, or when credit is short.
        for history, pairs, cap in (([failed], 1, 100000), ([], 12, 100000), ([failed], 12, 20000)):
            plan = B.plan(history, 1000, 3, pairs, cap-29)
            self.assertIsNone(B.review(plan, waiting, cap))

    def test_feedback_and_fixed_control(self):
        for interval, success, expected in ((1, True, 1), (2, False, 4), (8, True, 4), (16, False, 16)):
            due = dict(due=True, interval=interval, waited=interval-1)
            self.assertEqual(B.next_interval(due, success, True), dict(interval=expected, waited=0))
            self.assertEqual(B.next_interval(due, success, False), dict(interval=interval, waited=0))
        s = dict(practice=dict(score=100), proposed=dict(score=80), validation=dict(score=130),
                 challenge=dict(score=120), plan=dict(pairs=12), projected_saving=102)
        self.assertEqual(B.retry_credit(s), 0)
        self.assertEqual(B.retry_credit(dict(s, adopted_program=True, adopted_policy=True)), 120)

    def test_invalid_schedule_cannot_be_restored(self):
        for bad in (dict(interval=0, waited=0), dict(interval=2, waited=2),
                    dict(interval=4, waited=False), dict(interval=99, waited=0)):
            machine = dict(E.initial(), revisit={B.GOALS[1]: dict(full=bad)})
            state = dict(v1.continual.initial(), improver=machine)
            with self.assertRaises(ValueError):
                v1.decode(*v1.encode(state))

    def test_cutoff_retains_incumbent_and_charges_the_miss(self):
        # Replay a real cold fit under a price ceiling that cannot cover
        # the full challenge. No post-exhaustion candidate may be installed.
        goal = B.GOALS[1]
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/'job.json'
            pair = []
            with v1.Session(Path(tmp)/'engine.db') as session:
                for _, mission, answer in list(recurring(71))[:2]:
                    path.write_text(json.dumps(mission))
                    row = session.process(path, 1000000, reference=answer, mode='frozen')
                    op = row['operations'][0]
                    pair.append(dict(mission=mission, task=row['task'], work=op['work'],
                                     profile=op['profile'], operation=op['id']))
        state = dict(v1.continual.initial(), seen=20)
        machine = E.initial()
        machine.update(used=[str(i) for i in range(20)],
                       returns={goal: [dict(action='full', cost=120000, rule=0, search=0)]},
                       revisit={goal: dict(full=dict(interval=2, waited=1))})
        meter, s = E.Meter(1000000), {}
        E.select_depth(machine, state, goal, pair, meter, s, 28, 'revisit')
        self.assertEqual(s['decision'], 'budget')
        self.assertEqual(meter.paid, s['retry']['limit'])
        self.assertEqual(meter.paid, sum(meter.count.values()))
        self.assertEqual(s['next_interval'], 4)
        self.assertEqual(machine['generation'], 0)
        self.assertFalse(state['policies'])

    def test_new_evidence_can_reverse_a_skip_after_restart(self):
        with TemporaryDirectory() as tmp:
            db, path = Path(tmp)/'session.db', Path(tmp)/'job.json'
            rows = []
            for i, (_, mission, answer) in enumerate(list(recurring(71))[:44], 1):
                path.write_text(json.dumps(mission))
                with v1.Session(db) as s:
                    before = s.status()
                    row = s.process(path, 1000000, mode='revisit', reference=answer,
                                    remaining=64, research=4000000)
                    self.assertEqual(row['status'], 'solved')
                    rows.append(row)
            with v1.Session(db) as s:
                data = dict(rows=rows, status=s.status())
                trace = audit(data)
                self.assertEqual(len(trace['forms']), 3)
                events = audit_prices(data, True, 64, 'revisit')
                self.assertEqual([e['index']+1 for e in events if 'retry' in e], [16, 26, 44])
                final = rows[-1]['research']
                self.assertEqual(final['plan']['action'], 'skip')
                self.assertIn('adopted_program', final)
                self.assertEqual(s.rollback()['digest'], before['digest'])
                self.assertEqual(s.status()['inventory'], before['inventory'])
                final['retry']['waited'] = 0
                with self.assertRaisesRegex(ValueError, 'wrong retry schedule'):
                    audit_prices(data, True, 64, 'revisit')
