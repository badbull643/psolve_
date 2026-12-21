"""Cooperation must preserve exact checks and account for every failed trial."""
import json
from pathlib import Path
import random
import subprocess
import sys
import tempfile
import unittest

import solve  # set up engine imports
import controller
import hub
import interfaces
from tasks import generator
from tests.test_entry import ANSWERS, ENTRY, ROOT
from tests.test_full import mission
from tests.test_integrated import task
from tests.test_meta import trial


CHAIN = mission('count(s, sequences(integers(0, 1), 8), '
                'forall(i, integers(0, 6), s[i] != s[i+1]))')


class Plugin:
    def __init__(self, name, run):
        self.name, self.run = name, run


class Hub(unittest.TestCase):
    def check_bill(self, report, cap):
        self.assertLessEqual(report['work'], cap)
        self.assertEqual(report['work'], sum(report['ledger'].values()))
        self.assertEqual(report['work'], sum(row['work'] for row in report['log']))
        for row in report['log']:
            self.assertLessEqual(row['work'], row['budget'])
        json.dumps(report)

    def test_scoped_structural_identity_and_snapshot(self):
        store = hub.WitnessStore()
        payload = {'a': [True], 'b': 3}
        self.assertTrue(store.add(hub.Witness('probe', 'strict', payload, 'first')))
        payload['a'][0] = 4
        self.assertFalse(store.add(hub.Witness('probe', 'strict', {'b': 3, 'a': [True]}, 'next')))
        self.assertTrue(store.add(hub.Witness('probe', 'strict', {'a': [1], 'b': 3}, 'next')))
        store.query('probe', 'strict')[0].payload.clear()
        self.assertTrue(store.rejects(lambda x: x['a'][0] is True, 'probe', 'strict'))
        self.assertFalse(store.rejects(lambda x: True, 'probe', 'approximate'))
        self.assertFalse(store.query('probe', 'strict', (1,)))
        self.assertEqual(len(store), 2)

    def test_arena_slice_and_fallback(self):
        def expensive(t, a, w, o, m, lib):
            self.assertIs(a.m, m)
            a.datum(list(range(50)))
            self.fail('arena bypassed slice')

        def cheap(t, a, w, o, m, lib):
            self.assertIs(a.m, m)
            return hub.PluginResult('done', a.datum(9).atom, work=m.paid)

        h = hub.UnifiedCoordinator([Plugin('big', expensive), Plugin('small', cheap)])
        r = h.solve(None, 20)
        self.check_bill(r, 20)
        self.assertEqual((r['value'], r['work']), (9, 11))
        self.assertEqual(r['log'][0]['status'], 'too_costly')
        self.assertEqual(h.solve(None, 0)['status'], 'too_costly')

    def test_oversize_external_receipt_cannot_win(self):
        h = hub.UnifiedCoordinator([Plugin('external', lambda *args: hub.PluginResult('done', 5, work=12))])
        r = h.solve(None, 10)
        self.check_bill(r, 10)
        self.assertEqual(r['status'], 'too_costly')
        self.assertNotIn('value', r)

    def test_duplicate_progress_stops(self):
        def duplicate(t, a, w, o, m, lib):
            self.assertEqual(len(o), len(w))
            m.pay('trial')
            return hub.PluginResult('progress', objects=[hub.BObject(a.atom(7), 'atom')],
                                    witnesses=[hub.Witness('k', 'test', [1], 'duplicate')])
        h = hub.UnifiedCoordinator([Plugin('duplicate', duplicate)])
        r = h.solve(None, 30, 20)
        self.check_bill(r, 30)
        self.assertEqual(len(r['log']), 2)
        self.assertEqual(r['log'][1]['new_objects'], 0)
        self.assertEqual(r['log'][1]['new_witnesses'], 0)

    def test_controller_charges_depth_and_delay(self):
        def frames(plugin, rnd, share):
            return dict(broad=dict(price=1, rule=3, search=0, work=1)), dict(waited=0, interval=4)

        def propose(t, a, w, o, m, lib):
            return hub.PluginResult('progress', witnesses=[hub.Witness('k', 't', 0, 'test')])

        h = hub.UnifiedCoordinator([Plugin('test', propose)],
                                   gate=hub.controller_gate(controller.SEED, frames))
        r = h.solve(None, 1000)
        self.check_bill(r, 1000)
        self.assertEqual(r['log'][0]['budget'], 500)
        self.assertEqual(r['log'][1]['status'], 'skipped')
        self.assertGreater(r['ledger']['test/control_instruction'], 0)

    def test_all_projection_examples_outlive_exhaustion(self):
        t = task(CHAIN)
        first = hub.ProjectionPlugin('forward')
        second = hub.ProjectionPlugin('forward')
        h = hub.UnifiedCoordinator([first, second],
                                   gate=lambda p, r, share, m: 700 if p is first else share)
        r = h.solve(t, 5000)
        self.check_bill(r, 5000)
        a, b = r['log']
        self.assertEqual(a['status'], 'too_costly')
        self.assertGreater(a['new_witnesses'], 1)
        self.assertEqual(b['trace']['shared_examples'], a['new_witnesses'])
        self.assertGreater(b['trace']['shared_rejections'], 0)
        self.assertEqual(r['value'], 2)
        self.assertTrue(h.objects[0].verified)
        self.assertEqual(h.objects[0].term, tuple(h.library[0]))
        h2 = hub.UnifiedCoordinator([second], h.library)
        again = h2.solve(t, 5000)
        self.assertTrue(again['log'][0]['trace']['reused'])
        self.assertEqual(again['log'][0]['trace']['shared_examples'], 0)
        self.assertEqual(h.solve(t, 0)['witnesses'], 0)

    def test_projection_matches_direct_work_and_answers(self):
        rng = random.Random(12)
        for family in ('subsets', 'strings', 'permutations'):
            for _ in range(5):
                m, answer, _ = generator.MAKERS[family](rng, n=5)
                t = task(m)
                for order in ('connected', 'forward', 'reverse'):
                    direct = interfaces.evaluate(t, 200000, order)
                    r = hub.UnifiedCoordinator([hub.ProjectionPlugin(order)]).solve(t, 200000)
                    self.check_bill(r, 200000)
                    self.assertEqual(r['value'], answer)
                    self.assertEqual(r['work'], direct['work'] + r['ledger']['projection/projection_scope'])
                    self.assertEqual(r['witnesses'], direct['trace']['counterexamples'])

    def test_false_examples_and_wrong_order_cannot_prune(self):
        def bad(t, a, w, o, m, lib):
            for order, row in [((0, 1), (0, 0, 0, True)), (tuple(range(8)), (0, 0, 0, False)),
                               (tuple(range(8)), (7, 0, 0, True)), (tuple(range(8)), (1,))]:
                w.add(hub.Witness('projection', hub.MINIMAL, row, 'bad', order))
            return hub.PluginResult('progress')
        r = hub.UnifiedCoordinator([Plugin('bad', bad), hub.ProjectionPlugin('forward')]).solve(task(CHAIN), 5000)
        self.assertEqual(r['value'], 2)
        self.assertEqual(r['log'][1]['trace']['shared_examples'], 0)
        self.assertEqual(interfaces.evaluate(task(CHAIN), 5000, (0, 0))['status'], 'unsupported')

    def test_meta_examples_and_order_reach_projection(self):
        h = hub.UnifiedCoordinator([hub.MissionPlugin('meta'), hub.ProjectionPlugin('meta')])
        r = h.solve(trial(8), 4000, 1)
        self.check_bill(r, 4000)
        a, b = r['log']
        self.assertEqual(a['new_witnesses'], 2)
        self.assertEqual(b['trace']['shared_examples'], 2)
        self.assertEqual(b['trace']['order'], a['trace']['evidence']['order'])
        self.assertGreater(b['trace']['shared_rejections'], 0)
        self.assertEqual((r['winner'], r['value']), ('projection', 3*2**7))
        self.assertFalse(h.objects[0].verified)
        self.assertTrue(h.objects[1].verified)

    def test_native_meters_and_conjectures(self):
        v = mission('total(i,integers(1,n),i//3)', n=9000)
        for name, source, answer in [('meta', trial(4), 24), ('shape', task(v), sum(i//3 for i in range(1,9001)))]:
            r = hub.UnifiedCoordinator([hub.MissionPlugin(name)]).solve(source, 200000, 1)
            self.check_bill(r, 200000)
            self.assertEqual(r['value'], answer)
            self.assertGreater(r['ledger'][name+'/native'], 0)
        h = hub.UnifiedCoordinator([hub.MissionPlugin('openlab')])
        r = h.solve(v, 600000, 1)
        self.check_bill(r, 600000)
        self.assertNotIn('value', r)
        self.assertEqual(h.objects[0].kind, 'conjecture')
        self.assertFalse(h.objects[0].verified)

    def test_cli_and_checker(self):
        command = [sys.executable, str(ROOT/'solve.py'), str(ENTRY/'E1.json'), '--budget', '300000', '--hub-trial']
        r = json.loads(subprocess.check_output(command))
        self.assertEqual(r['solved_by'], 'hub')
        self.assertEqual(r['routes'][0]['evidence']['winner'], 'psolve')
        self.assertTrue(r['routes'][0]['evidence']['log'][0]['trace']['evidence']['proof_replayed'])
        self.assertEqual(r['boundary']['submissions'], 1)
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder)/'mission.json'
            path.write_text(json.dumps(CHAIN))
            r = solve.run(path, 50000, reference=3, max_submissions=1, hub_trial=True)
            self.assertEqual(r['routes'][0]['check'], 'fail')
            self.assertEqual(r['boundary']['submissions'], 1)
            self.assertNotEqual(r['status'], 'solved')

    def test_trial_reserves_fallback_and_preserves_ordinary_mode(self):
        path = ROOT/'harness/step1/enc_v188/A04.json'
        old = solve.run(path, 1000000, reference=ANSWERS['A04'], use_hub=False)
        self.assertNotIn('hub', [x['name'] for x in old['routes']])
        r = solve.run(path, 1000000, reference=ANSWERS['A04'], hub_trial=True)
        self.assertEqual(r['routes'][0]['name'], 'hub')
        self.assertLessEqual(r['routes'][0]['paid'], (1000000-r['ledger']['entry/read'])//2)
        self.assertEqual(r['status'], 'solved')
        self.assertEqual(r['solved_by'], 'portfolio')
        self.assertEqual(r['answer'], old['answer'])
        self.assertEqual(r['paid'], sum(r['ledger'].values()))
        self.assertEqual(r['boundary']['submissions'], 1)

    def test_no_duplicate_fold_without_a_compatible_planner(self):
        for pid, budget in [('A02', 200000), ('A07', 1000000)]:
            path = ROOT/'harness/step1/enc_v188'/(pid+'.json')
            r = solve.run(path, budget, reference=ANSWERS[pid], hub_trial=True)
            self.assertNotIn('hub', [row['name'] for row in r['routes']])
            self.assertEqual(r['status'], 'solved')
