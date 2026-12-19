"""Executable controller decisions, prospective replacement and a frozen control."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest

import v1
import controller as C
import evolution as E
import invention
import search_budget as B
from harness.v1.recursive import audit, audit_prices, recurring


class Controller(unittest.TestCase):
    def test_seed_matches_supplied_decisions(self):
        for uses in (0, 17, 24, 32, 96):
            for pairs in (0, 4, 20):
                for cap in (0, 5000, 11000, 100000):
                    frame = {}
                    history = [dict(action='full', cost=45127, rule=100, search=1201)]
                    plan = B.plan(history, 1000, uses, pairs, cap, frame)
                    self.assertEqual(C.decide('rank', C.SEED['rank'], frame, E.Meter(200)),
                                     plan['action'])
        for interval in (1, 2, 4, 8, 16):
            for waited in range(interval):
                frame = dict(interval=interval, waited=waited)
                self.assertEqual(C.decide('delay', C.SEED['delay'], frame, E.Meter(200)),
                                 'retry' if waited+1 == interval else 'skip')

    def test_closed_language_and_meter(self):
        for site, invalid in [('rank', True), ('rank', 'reference'), ('delay', 'price'),
                              ('rank', ['eval', 'work', 0]), ('rank', ['add', 'price']),
                              ('delay', ['add', 1, ['sub', 1, ['add', 1, ['add', 1, 1]]]])]:
            with self.assertRaises(ValueError):
                C.decide(site, invalid, {}, E.Meter(1000))
        with self.assertRaises(E.Exhausted):
            C.decide('rank', C.SEED['rank'], {}, E.Meter(1))
        self.assertFalse(C.responsive('rank', 0, E.Meter(1000)))
        self.assertFalse(C.responsive('delay', ['sub', 0, 'interval'], E.Meter(1000)))
        state = C.initial()
        state['program']['rank'] = 'price'
        with self.assertRaises(ValueError):
            C.validate(state)

    def test_cannot_erase_a_productive_decision_or_reuse_evidence(self):
        frame = dict(full=dict(price=10, rule=3, search=12, work=1))
        tasks = ['first', 'second']
        for repeated, successful in ((True, False), (False, True)):
            state = C.initial()
            event = {}
            C.study(state, 'rank', frame, 'full', tasks, E.R.SEED, False, E.Meter(12000), event)
            self.assertIn('nominee', event)
            validation = {}
            action = C.vote(state, 'rank', frame, E.Meter(500), validation)
            self.assertEqual(validation['rank']['vote'], 'skip')
            C.study(state, 'rank', frame, action, tasks if repeated else ['third', 'fourth'],
                    E.R.SEED, successful, E.Meter(12000), validation['rank'])
            self.assertFalse(state['pending'])
            self.assertEqual(state['generation'], 0)
            if successful:
                C.study(state, 'rank', frame, 'full', ['fifth', 'sixth'],
                        E.R.SEED, False, E.Meter(12000), {})
                self.assertFalse(state['pending'])

    def test_partial_study_is_billed_and_cannot_install(self):
        meter = E.Meter(10)
        state = C.initial()
        event = dict(original='full', rank=dict(action='full', frame={}))
        log = dict(controller=event, tasks=['one', 'two'], decision='reject')
        C.finish(state, E.R.SEED, meter, log)
        self.assertEqual(event['rank']['study'], 'exhausted')
        self.assertEqual(meter.paid, sum(meter.count.values()))
        self.assertEqual(meter.paid, 10)
        self.assertEqual(state, C.initial())


class Worker(unittest.TestCase):
    def play(self, count, horizon, mode='controller'):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        db = Path(tmp.name)/'engine.db'
        path = db.with_suffix('.json')
        rows = []
        for i, (_, mission, answer) in enumerate(list(recurring(71))[:count]):
            path.write_text(json.dumps(mission))
            with v1.Session(db) as session:
                old = session.status()
                row = session.process(path, 1000000, remaining=horizon, research=1000000,
                                      reference=answer, mode=mode)
                self.assertEqual(row['status'], 'solved')
                rows.append(row)
                if i == 7 and horizon == 96 and mode == 'controller':
                    self.assertEqual(session.rollback()['digest'], old['digest'])
                    again = session.process(path, 1000000, remaining=horizon, research=1000000,
                                            reference=answer, mode=mode)
                    self.assertEqual(again['research'], row['research'])
        with v1.Session(db) as session:
            data = dict(rows=rows, status=session.status())
        audit(data)
        return data, audit_prices(data, True, horizon, mode)

    def test_generator_edits_rank_then_new_controller_vetoes_search(self):
        run, trace = self.play(10, 96)
        studies = [r['research'] for r in run['rows']]
        nomination = studies[5]['controller']['rank']['nominee']
        self.assertNotEqual(nomination['proposer'], invention.digest(E.R.SEED))
        replacement = studies[7]['controller']['rank']['adopted']
        self.assertEqual(replacement['program']['rank'], nomination['code'])
        self.assertEqual(studies[9]['controller']['active'], replacement)
        self.assertTrue(trace[-1]['changed'])
        self.assertEqual(studies[9]['decision'], 'skip')
        self.assertNotIn('source', studies[9])
        studies[7]['controller']['rank']['vote'] = 'full'
        with self.assertRaisesRegex(ValueError, 'controller replay mismatch'):
            audit_prices(run, True, 96, 'controller')

    def test_fixed_control_keeps_seed(self):
        run, trace = self.play(10, 96, 'controller-fixed')
        self.assertFalse(any(d['changed'] for d in trace))
        self.assertEqual(run['rows'][9]['research']['plan']['action'], 'full')
        self.assertIsNone(run['status']['inventory']['controller'])

    def test_learned_retry_timing_survives_restart(self):
        run, trace = self.play(32, 32)
        program = run['status']['inventory']['controller']['program']
        self.assertNotEqual(program['delay'], C.SEED['delay'])
        self.assertTrue(any(e['changed'] and e['generation'] for e in trace))
