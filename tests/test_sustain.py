"""Autonomous measurement pacing, durability and honest cumulative comparisons."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest

import v1
import evolution as E
import opportunity as O
from harness.v1 import payback as P

S = P.S


class Sustain(unittest.TestCase):
    def test_no_debt_forgiveness_and_resume(self):
        machine = E.initial()
        state = dict(policies={}, seen=4)
        goal = 'run debit'
        data = machine['sustain'] = O.initial()
        payments = iter([13, 13, 50, 13])
        probes = []

        def skip(machine, state, goal, pair, meter, log, remaining, mode, evidence):
            meter.pay('plan', next(payments))
            log.update(decision='skip', tasks=pair, goal=goal)

        def reject(machine, state, goal, pair, meter, trial, *args, **kwargs):
            probes.append(pair)
            meter.pay('try', 48)
            trial.update(decision='reject')

        for i, (before, after) in enumerate([(0, -42), (-42, -36), (-36, 7), (7, 13)]):
            log, meter = {}, E.Meter(100)
            O.investigate(machine, state, goal, [str(i), str(i+4)], meter, log, 64, 'sustain',
                          skip, reject)
            e = log['value']
            self.assertEqual(e['balance_before'], before)
            self.assertEqual(e['balance_after'], after)
            self.assertEqual(meter.paid, e['measurement']+e['live_work'])
            self.assertEqual(e['status'], ['closed', 'paused', 'paused', 'spaced'][i])
            E.validate(machine)
        self.assertEqual(len(probes), 1)
        self.assertEqual(data['skips'][goal], 2)
        self.assertEqual(len(data['history'][goal]), 1)
        data['balance'] = True
        with self.assertRaises(ValueError):
            E.validate(machine)

    def test_in_flight_trial_finishes_in_debt(self):
        machine = E.initial()
        state = dict(policies={}, seen=10)
        data = machine['sustain'] = O.initial()
        data['balance'] = -5000
        O.open_trial(data, {}, O.snapshot(machine, state), 'run debit', dict(tasks=['a', 'b']),
                     'paid', 'full', 15)

        def decline(machine, state, goal, pair, meter, log, remaining, mode, evidence):
            meter.pay('rank', 5)
            log.update(tasks=pair, decision='skip', plan={})

        for i in range(O.FOLLOW):
            log = {}
            O.investigate(machine, state, 'run debit', [str(i), str(i+4)], E.Meter(200), log,
                          64, 'sustain', decline, None)
            self.assertEqual(log['value']['follow']['pairs'], i+1)
            E.validate(machine)
        self.assertIsNone(data['pending'])
        self.assertEqual(log['value']['closed']['net'], -15)
        self.assertEqual(data['balance'], -5000-7*O.FOLLOW)

    def test_research_exhaustion_never_draws_from_balance(self):
        machine = E.initial()
        machine['sustain'] = dict(O.initial(), balance=1000000)
        log, meter = {}, E.Meter(3)
        O.investigate(machine, dict(seen=2, policies={}), 'run debit', [], meter, log, 64,
                      'sustain', E.select_depth, E.round_trip)
        self.assertEqual(meter.paid, 3)
        self.assertEqual(log['value']['status'], 'censored')
        self.assertEqual(log['value']['balance_after'], 999997)
        self.assertFalse(machine['sustain']['history'])

    def test_database_restart_and_undo_keep_accounting(self):
        cases = list(S.H.recurring(72))
        with TemporaryDirectory() as tmp:
            db, path = Path(tmp)/'worker.db', Path(tmp)/'job.json'
            for i, (_, mission, ref) in enumerate(cases[:4]):
                path.write_text(json.dumps(mission))
                with v1.Session(db) as session:
                    previous = session.status()
                    r = session.process(path, S.V.CAP, reference=ref, research=S.V.CAP,
                                        mode='sustain', remaining=64)
                    self.assertEqual(r['status'], 'solved')
                    if i == 1:
                        balance = r['research']['value']['balance_after']
                        self.assertEqual(session.status()['inventory']['value']['sustain']['balance'], balance)
                    if i == 3:
                        self.assertEqual(r['research']['value']['balance_before'], balance)
                        restored = session.rollback()
                        self.assertEqual(restored['digest'], previous['digest'])
                        self.assertEqual(restored['paid'], previous['paid']+r['paid'])

    def test_payback_requires_matched_answers_and_charges_rejections(self):
        def job(i, solving=10, research=0):
            return dict(task=i, solve=solving, research=dict(work=research), status='solved',
                        rejected=False)

        base = [job(i) for i in range(5)]
        rows = [job(0, 9), job(1, 9, 3), job(2, 9), job(3, 8), job(4, 8)]
        result = P.compare(rows, base)
        self.assertEqual(result['curve'], [1, -1, 0, 2, 4])
        self.assertEqual((result['first'], result['ahead_through_end']), (1, 4))
        rows[-1]['rejected'] = True
        self.assertIsNone(P.compare(rows, base)['first'])
        rows[-1]['rejected'] = False
        rows[-1]['status'] = 'unknown'
        self.assertIsNone(P.compare(rows, base)['ahead_through_end'])
        rows[-1]['task'] = 99
        with self.assertRaises(ValueError):
            P.compare(rows, base)

    def test_streams_are_distinct_and_reproducible(self):
        cases = S.workload(71, 'shift')
        self.assertEqual(cases, S.workload(71, 'shift'))
        self.assertEqual([c[0] for c in cases[::128]], ['inverse', 'sum', 'inverse', 'sum'])
        self.assertEqual(len({json.dumps(c[1], sort_keys=True) for c in cases}), S.JOBS)
        self.assertEqual(S.worker('reuse', 0), S.worker('ignore', 0))
        self.assertEqual(S.worker('reuse', 31), 'value')
        self.assertEqual(S.worker('reuse', 32), 'value-use')
        self.assertEqual(S.worker('sustain', 32), 'sustain')
