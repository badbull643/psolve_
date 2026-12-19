"""Delayed value must be causal, bounded and separate from live discovery."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch
import json
import unittest

import v1
import evolution as E
import opportunity as O
from harness.v1.value import H, audit


class Value(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.db = Path(tmp.name)/'value.db'
        self.path = self.db.with_suffix('.json')

    def attempt(self, session, case, mode='value', horizon=64, research=1_000_000):
        _, mission, ref = case
        self.path.write_text(json.dumps(mission))
        row = session.process(self.path, 1_000_000, reference=ref, mode=mode, remaining=horizon,
                              research=research)
        self.assertEqual(row['status'], 'solved')
        self.assertEqual(row['boundary']['submissions'], 1)
        self.assertEqual(row['paid'], row['solve']+row['research']['work'])
        self.assertLessEqual(row['research']['work'], research)
        return row

    def test_repricing_can_rescue_or_suppress_only_an_available_depth(self):
        for prior, gross, original, expected in [(-1, 50, 'skip', 'full'), (1, 0, 'full', 'skip')]:
            frame = dict(full=dict(rule=3, search=7+prior, price=10, work=2))
            rank = H.C.SEED['rank']
            self.assertEqual(H.C.decide('rank', rank, frame, E.Meter(500)), original)
            changes = O.reprice(frame, [dict(depth='full', cost=10, gross=gross),
                                        dict(depth='focus', cost=2, gross=5000)])
            self.assertEqual(list(changes), ['full'])
            self.assertEqual(changes['full']['observations'], 1)
            self.assertEqual(frame['full']['price'], 10)
            self.assertEqual(H.C.decide('rank', rank, frame, E.Meter(500)), expected)

    def test_skipped_search_acquires_only_in_copy(self):
        cases = list(H.recurring(71))
        pair = []
        with v1.Session(self.db) as session:
            for case in cases[:2]:
                r = self.attempt(session, case, 'frozen')
                op = r['operations'][0]
                pair.append(dict(task=r['task'], mission=case[1], profile=op['profile'],
                                 work=op['work'], operation=op['id']))
        goal = op['goal']
        machine, state = E.initial(), dict(policies={}, seen=2)
        original = deepcopy((machine, state))
        log = dict(tasks=[r['task'] for r in pair])
        for cap in (12, 1_000_000):
            data, event, meter = O.initial(), {}, E.Meter(cap)
            O.probe(data, machine, state, goal, pair, 96, meter, log, event, E.round_trip)
            self.assertEqual(meter.paid, sum(event['probe']['ledger'].values()))
            self.assertLessEqual(meter.paid, min(cap, O.PROBE_CAP))
            self.assertEqual((machine, state), original)
            self.assertFalse(data['history'])
            if cap == 12:
                self.assertEqual(event['status'], 'censored')
                self.assertIsNone(data['pending'])
        self.assertEqual(data['pending']['other']['machine']['generation'], 1)
        self.assertNotIn('other', O.describe(data)['pending'])
        O.validate(data, E.validate)
        data['pending']['other']['machine']['value'] = O.initial()
        with self.assertRaises(ValueError):
            O.validate(data, E.validate)

    def test_both_directions_charge_acquisition_and_allow_idle_discovery(self):
        def alternate(machine, state, goal, pair, meter, log, *args):
            meter.pay('work', 12)
            log.update(decision='skip', plan={})

        for origin, live, expected in [('paid', 9, 12), ('skip', 9, -12), ('skip', 12, 0)]:
            data, event, machine = O.initial(), {}, E.initial()
            goal = 'run debit'
            O.open_trial(data, event, O.snapshot(machine, dict(policies={})), goal,
                         dict(tasks=['a', 'b']), origin, 'full', 5)
            p = data['pending']
            for i in range(O.FOLLOW):
                log = dict(decision='skip', tasks=[str(2*i), str(2*i+1)])
                event = dict(live_cap=100, live_work=live)
                self.assertTrue(O.follow(p, machine, dict(seen=2), goal, [], 12, E.Meter(120),
                                         log, event, None, alternate, None))
                self.assertFalse(data['history'])
            with self.assertRaises(ValueError):
                O.follow(p, machine, {}, goal, [], 12, E.Meter(120), log, event, None, alternate, None)
            O.record(data, p, event)
            self.assertEqual(event['closed']['gross'], expected)
            self.assertEqual(event['closed']['net'], expected-5)
            O.validate(data, E.validate)
            data['history'][goal][0]['net'] += 1
            with self.assertRaises(ValueError):
                O.validate(data, E.validate)

    def test_policy_requires_two_verified_replays_and_fresh_fit(self):
        p = dict(tasks=['a','b'], pairs=0, earlier=['old'], gross=0, origin='skip',
                 other=dict(machine=E.initial(), policies={}))
        pair = [dict(task='old'), dict(task='fresh')]
        log = dict(tasks=['old','fresh'], decision='skip')

        def alternate(machine, state, goal, pair, meter, log, *args):
            meter.pay('work', 10)
            log.update(plan={}, decision='skip')

        for value in (None, 7):
            event = dict(live_cap=100, live_work=10)
            with patch.object(O.continual, 'replay', side_effect=[12, value]) as replay:
                valid = O.follow(p, E.initial(), dict(seen=4), 'run debit', pair, 12, E.Meter(300),
                                 log, event, {}, alternate, None)
            self.assertEqual(replay.call_count, 2)
            self.assertEqual(valid, value is not None)
            if not valid:
                self.assertEqual(event['status'], 'unverified')
                self.assertEqual(p['pairs'], 0)
        self.assertEqual(p['gross'], 5)

    def test_delayed_feedback_restart_and_rollback(self):
        cases = list(H.recurring(72))
        rows = []
        with v1.Session(self.db) as session:
            for case in cases[:9]:
                rows.append(self.attempt(session, case))
            before = session.status()
            state = before['inventory']['value']['value']
            self.assertEqual(state['pending']['pairs'], 3)
            self.assertFalse(state['history'])
        with v1.Session(self.db) as session:
            close = self.attempt(session, cases[9])
            self.assertLess(close['research']['value']['closed']['net'], 0)
            self.assertNotIn('adjustments', close['research']['controller'])
            paid = session.status()['paid']
            undone = session.rollback()
            self.assertEqual(undone['digest'], before['digest'])
            self.assertEqual(undone['paid'], paid)
            for case in cases[9:12]:
                rows.append(self.attempt(session, case))
            self.assertEqual(close, rows[9])
            self.assertEqual(rows[-1]['research']['controller']['unadjusted'], 'full')
            self.assertEqual(rows[-1]['research']['plan']['action'], 'skip')
            stats = audit(dict(rows=rows, status=session.status()), 64)
            self.assertEqual(stats['changes'], 1)
            history = session.status()['inventory']['value']['value']['history']
            for case in cases[12:14]:
                last = self.attempt(session, case, mode='value-use')
            self.assertIn('adjustments', last['research']['controller'])
            self.assertNotIn('value', last['research'])
            self.assertEqual(session.status()['inventory']['value']['value']['history'], history)

    def test_interrupted_trial_is_not_a_loss(self):
        cases = list(H.recurring(71))
        with v1.Session(self.db) as session:
            for case in cases[:3]:
                self.attempt(session, case, horizon=96)
            row = self.attempt(session, cases[3], horizon=96, research=3)
            self.assertEqual(row['research']['value']['status'], 'censored')
            self.assertEqual(row['research']['work'], 3)
            self.assertEqual(session.status()['inventory']['value']['value'], O.initial())
            session.rollback()
            r = self.attempt(session, cases[3], mode='controller')
            self.assertIn('abandoned', r['research'])
            self.assertEqual(session.status()['inventory']['value']['value'], O.initial())

    def test_probe_spacing_recovers_on_profit_and_history_is_bounded(self):
        data, goal = O.initial(), 'run debit'
        for i, gross in enumerate([0, 0, 0, 0, 0, 10]):
            result = dict(tasks=['a', 'b'], origin='skip', goal=goal, cost=5,
                          gross=gross, pairs=O.FOLLOW, depth='full')
            O.record(data, result, {})
            self.assertEqual(data['skips'][goal]+1, [4, 8, 16, 16, 16, 2][i])
        self.assertEqual(len(data['history'][goal]), O.WINDOW)

    def test_paid_failure_corrects_a_profitable_forecast(self):
        # A single positive discovery once triggered a full search on every
        # subsequent pair of this stream, despite repeated paid failures.
        cases = list(H.recurring(650148057))
        with v1.Session(self.db) as session:
            for case in cases[:10]:
                row = self.attempt(session, case)
            self.assertGreater(row['research']['value']['closed']['net'], 0)
            self.attempt(session, cases[10])
            for mode in ('value', 'value-use'):
                last = self.attempt(session, cases[11], mode=mode)
                s = last['research']
                self.assertEqual(s['controller']['unadjusted'], 'skip')
                self.assertEqual(s['decision'], 'reject')
                loss = s['value_loss']
                self.assertEqual(loss['net'], -s.get('value', {}).get('live_work', s['work']))
                self.assertEqual(loss['gross'], 0)
                learned = session.status()['inventory']['value']['value']['history'][s['goal']]
                self.assertEqual(learned[-1], loss)
                if mode == 'value':
                    session.rollback()
            for case in cases[12:14]:
                last = self.attempt(session, case, mode='value-use')
            self.assertEqual(last['research']['plan']['action'], 'skip')
