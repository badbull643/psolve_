"""Checked guarded rewrites, run receipts and restartable shared research."""
from itertools import product
from pathlib import Path
import json
import random
import tempfile
import unittest

import questions_worker as worker
from questions import graph, coordinates, clock
from harness.questions import clock_compare as bench, clock_followup as second
from psolve.universal_discovery import Meter
from tests.test_research import prefix
from tests.test_full import mission

ROOT = Path(__file__).resolve().parents[1]
RELAY = json.loads((ROOT/'harness/questions/relay.json').read_text())


def ask(item,cap=200000):
    g = graph.Graph(graph.initial(),{},'recursive')
    root = g.add(graph.ask_spec(item),True)
    receipt = g.run(cap)
    assert receipt['work']==sum(receipt['ledger'].values())<=cap
    graph.check(g.d)
    return g.nodes[root]


class Clock(unittest.TestCase):
    def test_symbolic_count_slices(self):
        for n in range(1,6):
            for pattern in product('01*g',repeat=n):
                def mask(name):
                    return sum(1<<j for j,x in enumerate(pattern) if x==name)
                for k in range(pattern.count('g')+1):
                    r = dict(ones=mask('1'),zeros=mask('0'),count=[mask('g'),k])
                    xs = [x for x in range(1<<n) if coordinates.accepts(r,x)]
                    self.assertEqual(sorted(coordinates.starts(r,n,Meter(1000))),xs)
                    for i in range(1<<n):
                        outcomes = {(i&x).bit_count()%2 for x in xs}
                        self.assertEqual(coordinates.parity(i,r),outcomes.pop() if len(outcomes)==1 else None)

    def test_large_relay_no_expansion(self):
        n = 128
        s = dict(bits=n,rules=[dict(ones=1<<i,zeros=(1<<i)-1,flip=(3 if i+1<n else 1)<<i,price=i+1)
                              for i in range(n)])
        a = ask(dict(kind='clock',subject=s))['answer']
        self.assertEqual(a['arm'],'affine')
        self.assertEqual([x['mask'] for x in a['coordinates']],[(2<<i)-1 for i in range(n)])

    def test_offsets_and_singular_masks(self):
        s = dict(bits=2,rules=[dict(ones=0,zeros=1,flip=1,price=3),
                              dict(ones=2,zeros=0,flip=2,price=4)])
        a = ask(dict(kind='clock',subject=s))['answer']
        self.assertTrue(second.grade_coordinates(s,a['coordinates'],Meter(500)))
        self.assertEqual(a['coordinates'][0]['offset'],1)
        s = dict(bits=3,rules=[dict(ones=7,zeros=0,flip=i,price=1) for i in (1,2,3)])
        self.assertFalse(ask(dict(kind='coordinates',subject=s))['answer']['value'])

    def test_affine_failure_is_local(self):
        s = bench.make(random.Random(48),'unit',4)
        self.assertFalse(ask(dict(kind='coordinates',subject=s))['answer']['value'])
        a = ask(dict(kind='clock',subject=s))['answer']
        self.assertTrue(a['value'])
        self.assertTrue(bench.grade(s,a,Meter(5000)))
        self.assertEqual(max(t[0].bit_count() for t in a['terms']),2)
        self.assertEqual(a['pivots'],10)

    def test_verified_impossibility(self):
        r = dict(flip=1,ones=1,zeros=0,price=1)
        s = dict(bits=1,rules=[r,dict(r,price=2)])
        a = ask(dict(kind='coordinates',subject=s))['answer']
        self.assertTrue(a['value'])
        self.assertFalse(a['weighted'])
        a = ask(dict(kind='clock',subject=s))['answer']
        self.assertFalse(a['value'])
        self.assertTrue(bench.grade(s,a,Meter(100)))
        a['contradiction'].pop()
        self.assertFalse(bench.grade(s,a,Meter(100)))

    def test_all_arms_random_legal_starts(self):
        rng = random.Random(277)
        for n in range(1,5):
            for _ in range(20):
                s = dict(bits=n,rules=[])
                for j in range(rng.randrange(1,6)):
                    flip = rng.randrange(1,2**n)
                    ones = rng.randrange(2**n)
                    zeros = rng.randrange(2**n)&~ones
                    s['rules'].append(dict(flip=flip,ones=ones,zeros=zeros,price=rng.randint(1,3)))
                for arm in clock.ARMS:
                    a = ask(dict(kind='clock',subject=s,strategy=arm))['answer']
                    self.assertTrue(bench.grade(s,a,Meter(5000)))

    def test_invalid_or_partial(self):
        for bad in (dict(ones=1,zeros=1),dict(count=[1,1]),dict(flip=16),dict(price=True)):
            s = RELAY['subject']
            with self.assertRaises(ValueError):
                graph.ask_spec(dict(RELAY,subject=dict(s,rules=[dict(s['rules'][0],**bad)])))
        for cap in (1,5,50,100):
            node = ask(dict(RELAY,strategy='construction'),cap)
            self.assertNotIn('answer',node)
            self.assertEqual(node['state'],'paused')

    def test_saved_draws_against_grader(self):
        for name,tag in [('guarded',bench.fingerprint()),('guarded-followup',second.fingerprint())]:
            d = json.loads((ROOT/'harness/questions/results'/(name+'.json')).read_text())
            self.assertEqual(d['freeze'],tag)
            for i,family in enumerate(bench.FAMILIES):
                rng = random.Random(d['seed']+i)
                tasks = [bench.make(rng,family,n) for n in bench.SIZES]
                for arm,run in d['families'][family].items():
                    self.assertEqual(run['setup'],sum(run['setup_ledger'].values()))
                    self.assertEqual(run['work'],run['setup']+sum(x['work'] for x in run['rows']))
                    self.assertLessEqual(run['work'],d['cap'])
                    self.assertEqual(run['wrong'],0)
                    self.assertEqual(len(run['rows']),len(tasks))
                    for s,row in zip(tasks,run['rows']):
                        self.assertEqual(bench.sha256(json.dumps(s,sort_keys=True).encode()).hexdigest(),
                                         row['input'])
                        self.assertEqual(row['work'],sum(row['ledger'].values()))
                        self.assertLessEqual(row['work'],row['cap'])
                        if row['status']=='verified':
                            a = row['answer']
                            if 'coordinates' in a:
                                self.assertTrue(second.grade_coordinates(s,a['coordinates'],Meter(100000)))
                            else:
                                self.assertTrue(bench.grade(s,a,Meter(100000)))

    def test_parallel_queues_share_one_bill_and_restart(self):
        with tempfile.TemporaryDirectory() as td:
            db,source = Path(td)/'s.db',Path(td)/'m.json'
            source.write_text(json.dumps(prefix('x')))
            with worker.Session(db) as session:
                r = session.process(source,100000,mode='hub',research=0)
                self.assertIn('queued',r['research'])
                source.write_text(json.dumps(mission('total(i,integers(-1,n),(43*i**2)%301)',n=100001)))
                session.process(source,100000,mode='hub',research=0)
                q = session.study(1,mode='hub',ask=RELAY)
                session.generation('waiting')
            with worker.Session(db) as session:
                before = session.status()['digest']
                r = session.study(160000,mode='hub')
                self.assertLessEqual(r['paid'],160000)
                roll = r['research']['hub_0']
                self.assertEqual(roll['work'],sum(roll['ledger'].values()))
                queues = roll['queues']
                self.assertEqual([t['plugin'] for t in queues],['questions','shape','inquiry'])
                self.assertEqual(sum(t['work'] for t in queues),r['paid'])
                self.assertEqual(session.questions(q['key'])['answer']['arm'],'affine')
                session.generation('waiting',True)
                self.assertEqual(before,session.status()['digest'])
