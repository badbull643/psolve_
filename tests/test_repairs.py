"""Finite witness contracts, independent small oracles and RC replay."""
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import json
import random
import tempfile
import unittest

import questions_worker as worker
from questions import graph, independent, obstructions
from psolve.universal_discovery import Meter
import hub_state

ROOT = Path(__file__).resolve().parents[1]
ITEM = json.loads((ROOT/'harness/questions/repair.json').read_text())


def ask(item,cap=500000):
    g = graph.Graph(graph.initial(),{},'recursive')
    key = g.add(graph.ask_spec(item),True)
    receipt = g.run(cap)
    assert receipt['work']==sum(receipt['ledger'].values())<=cap
    graph.check(g.d)
    node = g.nodes[key]
    assert node['state']=='answered',node
    return node['answer'],g


def brute(s,contract,prices):
    # Explicit alternative to witness-guided repair, including discards.
    best = None
    for use in product((False,True),repeat=len(prices)):
        cost = sum(w for w,x in zip(prices,use) if x)
        cols = [col for col,x in zip(s['options'],use) if x]
        for keep in product((False,True),repeat=len(cols)):
            live = s['base']+[c for c,x in zip(cols,keep) if x]
            if contract=='action_choice':
                valid = all(set.intersection(*(set(s['allow'][j]) for j in range(len(s['allow']))
                    if all(c[i]==c[j] for c in live))) for i in range(len(s['allow'])))
            else:
                valid = all(any(f[i]!=f[j] for f in live) or all(f[t[i]]==f[t[j]] for f in live)
                            for t in s['actions'] for i,j in combinations(range(len(t)),2))
            if valid:
                best = min(cost,best) if best is not None else cost
                break
    return best


def graph_case(family,seed):
    r = random.Random(seed)
    n = 20
    weights = [r.randrange(1,20) for _ in range(n)]
    def edge(i,j):
        if family=='clique':
            return True
        if family=='grid':
            return j-i==5 or (j-i==1 and i//5==j//5)
        if family=='band':
            return j-i<=4 and r.random()<0.5
        if family=='leaves':
            return i<10 and (i+10==j or j<10 and r.random()<0.35)
        return r.random()<(0.2 if family=='sparse' else 0.6)
    return dict(weights=weights,edges=[[i,j] for i,j in combinations(range(n),2) if edge(i,j)])

def graph_oracle(s):
    @lru_cache(None)
    def rec(choices):
        if not choices:
            return 0
        i = choices[0]
        return max(rec(choices[1:]),s['weights'][i]+rec(tuple(j for j in choices[1:] if [i,j] not in s['edges'])))
    return rec(tuple(range(len(s['weights']))))


class Purchases(unittest.TestCase):
    def test_feature_repair_oracle(self):
        r = random.Random(77)
        for c in ('updateability','action_choice'):
            for _ in range(50):
                def col():
                    return [r.randrange(2) for _ in range(5)]
                s = dict(base=[col()],options=[col() for _ in range(4)])
                if c=='action_choice':
                    s['allow'] = [r.sample([0,1,2],r.randrange(1,4)) for i in range(5)]
                else:
                    s['actions'] = [[r.randrange(5) for i in range(5)] for _ in range(2)]
                prices = [r.randrange(5) for _ in range(4)]
                ans,_ = ask(dict(kind='repair',contract=c,subject=s,prices=prices))
                self.assertEqual(ans.get('cost'), brute(s,c,prices))
                self.assertEqual(ans['value'],'cost' in ans)

    def test_group_not_pair(self):
        s = dict(base=[],options=[[1,1,0]],allow=[[0,1],[1,2],[0,2]])
        ans,g = ask(dict(ITEM,subject=s,prices=[7]))
        self.assertEqual(ans['cost'],7)
        failure = next(n['answer'] for n in g.nodes.values() if 'cut' in n.get('answer',{}))
        self.assertEqual(failure['evidence']['group'], [0,1,2])

    def test_relation_and_derivation(self):
        s = dict(base=[[0,0,0,1]],options=[[0,1,1,1],[1,0]],target=[0,1,1,0])
        a,g = ask(dict(kind='repair',subject=s,contract='expressibility',prices=[1,4]))
        self.assertEqual(a['chosen'],[1])
        self.assertIn(s['target'],[k for k,_ in a['certificate']['derivation']])
        for node in g.nodes.values():
            if node['spec']['kind']=='purchase' and not node['answer']['ok']:
                rel = node['answer']['evidence']['relation']
                self.assertNotIn(s['target'],rel)
                for x,y in product(rel,repeat=2):
                    self.assertIn([i & j for i,j in zip(x,y)],rel)
        s['options'] = s['options'][:1]
        a,_ = ask(dict(kind='repair',subject=s,contract='expressibility',prices=[1]))
        self.assertFalse(a['value'])

    def test_rational_fit_and_dual(self):
        item = dict(kind='repair',contract='linear_correction',prices=[2,2,3],
                    subject=dict(base=[],options=[[1,0],[0,1],[2,2]],target=[1,1]))
        a,g = ask(item)
        self.assertEqual(a['cost'],3)
        self.assertEqual(a['certificate']['coefficients'],[[1,2]])
        for node in g.nodes.values():
            if node['spec']['kind']=='purchase' and not node['answer']['ok']:
                from fractions import Fraction
                y = {i:Fraction(u,v) for i,u,v in node['answer']['evidence']['dual']}
                self.assertTrue(sum(y.values()))
                for i in node['spec']['chosen']:
                    self.assertEqual(sum(y.get(k,0)*x for k,x in enumerate(item['subject']['options'][i])),0)

    def test_reprice_restart_and_scope(self):
        with tempfile.TemporaryDirectory() as d:
            db = Path(d)/'s.db'
            with worker.Session(db) as s:
                low = s.study(2,mode='hub',ask=ITEM)
                self.assertNotIn('answer',low['node'])
                s.study(5000,mode='hub')
                self.assertEqual(s.questions(low['key'])['answer']['cost'],3)
                ids = s.questions(low['key'])['needs']
            with worker.Session(db) as s:
                before = [s.questions(k)['work'] for k in ids]
                r = s.study(10000,mode='hub',ask=dict(ITEM,prices=[1,1,20]))
                self.assertEqual(r['node']['answer']['chosen'],[0,1])
                self.assertTrue(set(ids)&set(r['node']['needs']))
                self.assertEqual(before,[s.questions(k)['work'] for k in ids])
                x = dict(ITEM,subject=dict(ITEM['subject'],allow=[[1]]*4))
                r = s.study(10000,mode='hub',ask=x)
                self.assertEqual(r['node']['answer']['cost'],0)
                self.assertFalse(set(ids)&set(r['node']['needs']))
                self.assertTrue(hub_state.catalog(s.read()[1])['certificates'])

    def test_invalid_costs_and_dimensions(self):
        for prices in ([-1,0,1],[True,1,1],[3,4],None):
            with self.assertRaises(ValueError):
                graph.ask_spec(dict(ITEM,prices=prices))
        with self.assertRaises(ValueError):
            graph.ask_spec(dict(ITEM,contract='other'))

    def test_branch_bound_against_masks(self):
        rng = random.Random(181)
        for n in range(1,9):
            for _ in range(15):
                costs = [rng.randrange(6) for i in range(n)]
                cuts = [rng.randrange(1<<n) for i in range(7)]
                oracle = min(((sum(c for i,c in enumerate(costs) if mask>>i & 1),mask.bit_count(),mask)
                              for mask in range(1<<n) if all(mask&v for v in cuts)),default=None)
                self.assertEqual(obstructions.minimum(costs,cuts,Meter(500000)),oracle)

    def test_exact_pruning_against_subsets(self):
        r = random.Random(341)
        observed = set()
        for n in range(2,11):
            for _ in range(10):
                w = [r.randrange(13) for _ in range(n)]
                edges = [list(pair) for pair in combinations(range(n),2) if r.random()<0.45]
                opt = max(sum(t*v for t,v in zip(row,w)) for row in product((0,1),repeat=n)
                          if all(not (row[i] and row[j]) for i,j in edges))
                for mode in independent.MODES:
                    a,_ = ask(dict(kind='independent',subject=dict(weights=w,edges=edges),pruning=mode))
                    self.assertEqual(a['value'],opt)
                    if mode=='adaptive':
                        observed.update(a['caps'])
        self.assertEqual(observed,{0,1,4})


    def test_twenty_vertex_controls(self):
        totals = {mode:[0,0] for mode in independent.MODES}
        for family in ('clique','grid','band','leaves','sparse','dense'):
            for seed in range(8):
                subject = graph_case(family,seed)
                self.assertEqual(independent.spec(dict(subject=subject))['pruning'],'mask')
                opt = graph_oracle(subject)
                for mode in independent.MODES:
                    m = Meter(10000000)
                    a = independent.solve(subject,mode,m)
                    self.assertEqual(a['value'],opt)
                    totals[mode][0] += a['generated']
                    totals[mode][1] += m.paid
        self.assertEqual(totals,dict(mask=[19616,24959],four=[8665,118468],
                                     full=[7355,226200],adaptive=[10942,70578],
                                     governed=[18608,29563]))
