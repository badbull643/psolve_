"""The V2 vocabulary must earn its names on fresh, independently checked jobs."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import random
import unittest

import v2
import v1
import own_cases
import vocabulary as N
from harness.feedback import problems as G
from tests.test_v1 import power


def inverse(a, b, degree=2):
    mission = G.inverse(random.Random(1), degree)
    mission['parameters'].update(a=a, b=b)
    return dict(mission=mission, reference=G.grade('inverse', degree, mission))


class Vocabulary(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.db = Path(folder.name)/'worker.db'
        self.path = self.db.with_suffix('.json')

    def run_job(self, job, mode='names', research=100000, good=True):
        self.path.write_text(json.dumps(job['mission']))
        with v2.Session(self.db) as s:
            row = s.process(self.path, 1000000, mode=mode, research=research, remaining=64,
                            reference=job['reference'])
        self.assertLessEqual(row['research']['work'], research)
        self.assertEqual(row['paid'], row['solve']+row['research']['work'])
        self.assertLessEqual(row['boundary']['submissions'], 1)
        if good:
            self.assertEqual(row['status'], 'solved')
            self.assertFalse(row['rejected'])
            self.assertEqual(row['answer'], job['reference'])
        return row

    def book(self):
        with v2.Session(self.db) as s:
            return s.read()[1]['vocabulary']

    def train(self, degree=2):
        return [self.run_job(inverse(i, i+1, degree)) for i in (3, 7, 11)]

    def test_prospectively_name_and_reuse_on_unseen_coefficients(self):
        a = self.run_job(inverse(3, 4))
        b = self.run_job(inverse(7, 8))
        self.assertFalse(N.available(self.book()))
        replay = self.run_job(inverse(7, 8))
        self.assertFalse(replay['research']['naming']['events'])
        self.assertFalse(N.available(self.book()))
        c = self.run_job(inverse(11, 12))
        e = c['research']['naming']['events'][0]
        self.assertEqual(e['action'], 'promote')
        self.assertEqual(e['sources'], [x['task'] for x in (a,b,c)])
        d = self.run_job(inverse(17, 19))
        self.assertEqual(d['research']['naming']['events'][0]['action'], 'use')
        self.assertEqual(len({r['operations'][0]['id'] for r in (a,b,c,d)}), 4)
        call = d['operations'][0]['library']
        self.assertTrue(call['matched'])
        self.assertGreater(len(call['calls']), 1)
        self.assertEqual(set(call['calls']), N.available(self.book()))
        self.assertEqual(self.book()['slots']['future lower bound/3']['hits'], 1)

    def test_nested_named_calls_as_B_operands(self):
        self.train()
        book = self.book()
        root = book['slots']['future lower bound/3']['name']
        m = N.Meter(10000)
        a = N.B.Arena(m)
        const = lambda x: a.call('term/const', a.atom(x))
        inner = a.call(root, const(3), const(2))
        outer = a.call(root, const(4), inner)
        composite = a.call('term/add', outer, const(1))
        result = N.compile_term(book, a, composite, m)
        self.assertEqual(own_cases.Run(m).value(result, {}), 4*(1+(3*(1+2**2))**2)+1)
        for invalid in (a.call('unregistered', inner), a.call(root, const(4)),
                        a.call(root, const(True), const(2)), a.call('term/exec', inner)):
            with self.assertRaises(N.Invalid):
                N.compile_term(book, a, invalid, m)
        with self.assertRaises(N.Invalid):
            N.compile_term(book, N.B.Arena(m), composite, m)
        with self.assertRaises(N.Exhausted):
            N.compile_term(book, a, composite, N.Meter(1))

    def test_new_definition_calls_a_previously_available_name(self):
        self.train()
        old = N.available(self.book())
        self.train(3)
        row = self.run_job(inverse(21, 25, 3))
        calls = row['operations'][0]['library']['calls']
        self.assertNotIn(calls[0], old)
        self.assertTrue(old.intersection(calls[1:]))
        self.assertGreaterEqual(len(calls), 3)

    def test_failed_generalisation_falls_back_and_learns_binding(self):
        self.train()
        failure = self.run_job(inverse(18, 12))
        self.assertFalse(failure['operations'][0]['library']['matched'])
        self.assertEqual(failure['research']['naming']['events'][0]['action'], 'withdraw')
        self.assertFalse(N.available(self.book()))
        self.run_job(inverse(21, 23))
        checked = self.run_job(inverse(49, 34))
        self.assertTrue(checked['operations'][0]['library']['matched'])
        self.assertEqual(checked['research']['naming']['events'][0]['action'], 'promote')
        slot = self.book()['slots']['future lower bound/3']
        self.assertTrue(any(isinstance(v, list) and v[0] == 'min' for v in slot['args']))

    def test_wrong_answer_cannot_promote(self):
        self.run_job(inverse(3, 4))
        self.run_job(inverse(7, 8))
        before = self.book()
        row = self.run_job(dict(inverse(13, 17), reference=-1), good=False)
        self.assertTrue(row['rejected'])
        self.assertEqual(before, self.book())
        self.assertFalse(N.available(before))

    def test_rollback_restores_pending_trial_and_preserves_bill(self):
        rows = self.train()
        with v2.Session(self.db) as session:
            self.assertTrue(session.status()['inventory']['vocabulary']['available'])
            undone = session.rollback()
            self.assertEqual(undone['paid'], sum(r['paid'] for r in rows))
            self.assertFalse(undone['inventory']['vocabulary']['available'])
        self.assertEqual(self.run_job(inverse(11, 12)), rows[-1])

    def test_starved_research_and_frozen_execution(self):
        self.run_job(inverse(3, 4))
        one = self.book()
        short = self.run_job(inverse(7, 8), research=50)
        self.assertEqual(short['research']['naming']['status'], 'budget')
        self.assertEqual(short['research']['work'], 50)
        self.assertEqual(self.book(), one)
        self.run_job(inverse(11, 12))
        self.run_job(inverse(19, 20))
        promoted = self.book()
        frozen = self.run_job(inverse(29, 30), mode='frozen')
        self.assertTrue(frozen['operations'][0]['library']['matched'])
        self.assertEqual(self.book(), promoted)
        self.assertEqual(frozen['research']['work'], 0)

    def test_corrupt_body_scope_binding_and_evidence_are_rejected(self):
        self.train()
        for field in ('body', 'scope', 'binding', 'sources'):
            book = deepcopy(self.book())
            slot = next(iter(book['slots'].values()))
            if field == 'body':
                book['definitions'][slot['name']]['body'] = ['call',slot['name'],['arg',0]]
            elif field == 'scope':
                slot['goal'] = 'run debit'
            elif field == 'binding':
                slot['args'][0] = -1
            else:
                slot['sources'][1] = slot['sources'][0]
            with self.assertRaises(ValueError):
                N.validate(book)

    def test_flat_and_recall_controls(self):
        for i in range(2, 7):
            row = self.run_job(inverse(i, i+1), mode='recall')
        self.assertFalse(self.book()['definitions'])
        self.assertTrue(row['operations'][0]['library']['paused'])
        for i in range(7, 11):
            row = self.run_job(inverse(i, i+1), mode='flat')
        self.assertEqual(len(row['operations'][0]['library']['calls']), 1)

    def test_v1_database_upgrade_and_combined_meter(self):
        job = inverse(3, 4)
        self.path.write_text(json.dumps(job['mission']))
        with v1.Session(self.db) as first:
            first.process(self.path, 1000000, reference=job['reference'], mode='memory')
            prior = first.status()
        self.run_job(inverse(6, 8), mode='full')
        row = self.run_job(inverse(9, 11), mode='full')
        s = row['research']
        self.assertEqual(sum(s['ledger'].values()), s['work'])
        self.assertEqual(s['naming']['work']+s['value']['measurement']+s['value']['live_work'], s['work'])
        with v2.Session(self.db) as session:
            self.assertEqual(session.status()['events'], prior['events']+2)
            self.assertIn('sustain', session.status()['inventory']['value'])

    def test_sums_preserve_exact_fallback(self):
        for i in range(5):
            row = self.run_job(power(4, 18000+i))
        self.assertTrue(row['operations'][0]['reused'])
        self.assertFalse(row['research']['naming']['events'])
        self.assertIn('exact', self.book()['slots']['discrete primitive/25'])
