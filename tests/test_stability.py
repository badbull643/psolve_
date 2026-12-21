"""Small exhaustive oracle for the finite updateability contract."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import unittest

import questions_worker
from questions import graph, stability
from psolve.universal_discovery import Meter

EXAMPLE = Path(__file__).resolve().parents[1]/'harness/questions/stability.json'


def oracle(columns, move):
    # A stable subset separating x,y must also separate any distinct
    # successor readings. Test every subset by pairs, without peeling.
    bad = []
    for x,y in combinations(range(len(move)), 2):
        def different(u, v):
            return sum(1 << i for i,c in enumerate(columns) if c[u] != c[v])
        bad.append((different(x,y), different(move[x], move[y])))
    possible = []
    for mask in range(1 << len(columns)):
        if all((mask & old) or not (mask & new) for old,new in bad):
            possible.append(mask)
    return possible


class Stability(unittest.TestCase):
    def test_all_four_state_pools_against_subsets(self):
        # Nonconstant binary columns up to complement with 0011 mandatory.
        pool = [[0,*v] for v in product(range(2),repeat=3) if v not in ((0,0,0),(0,1,1))]
        counts = Counter()
        for move in product(range(4), repeat=4):
            for bits in product(range(2),repeat=6):
                f = [[0,0,1,1]]+[row for b,row in zip(bits,pool) if b]
                s = dict(features=f, actions=[list(move)], mandatory=[0])
                r = stability.solve(s,0,Meter(10000))
                possible = oracle(f,move)
                survivor = sum(1 << i for i in r['survivors'])
                self.assertIn(survivor, possible)
                self.assertTrue(all(mask & survivor == mask for mask in possible))
                self.assertEqual(r['value'], any(mask & 1 for mask in possible))
                live = set(range(len(f)))
                for group in r['passes'][0]['deletions']:
                    for w in group:
                        x,y = w['pair']
                        self.assertTrue(all(f[i][x]==f[i][y] for i in live))
                        col = f[w['feature']]
                        self.assertNotEqual(col[move[x]],col[move[y]])
                    live.difference_update(w['feature'] for w in group)
                counts['failed' if not r['value'] else 'deleted' if len(live)<len(f) else 'stable']+=1
        self.assertEqual(counts,dict(stable=15232,deleted=96,failed=1056))

    def test_pullback_and_transition_replay(self):
        subject = json.loads(EXAMPLE.read_text())['subject']
        failure = stability.solve(subject,0,Meter(500))
        self.assertFalse(failure['value'])
        self.assertNotIn('updates',failure)
        r = stability.solve(subject,1,Meter(500))
        self.assertTrue(r['value'])
        self.assertFalse(r['original_feasible'])
        self.assertEqual(len(r['additions']),1)
        for i,k in enumerate(r['state']):
            self.assertEqual(r['codes'][k][0],subject['features'][0][i])
            for a,move in enumerate(subject['actions']):
                self.assertEqual(r['updates'][a][k],r['state'][move[i]])

    def test_multiple_actions_and_cap(self):
        s=dict(features=[[1,0,0,0]],actions=[[1,2,3,0],[3,0,1,2]],mandatory=[0])
        self.assertFalse(stability.solve(s,1,Meter(4000))['value'])
        r=stability.solve(s,2,Meter(4000))
        self.assertTrue(r['value'])
        for a,move in enumerate(s['actions']):
            self.assertEqual([r['updates'][a][i] for i in r['state']], [r['state'][x] for x in move])

    def test_limits_and_interrupted_search(self):
        q=json.loads(EXAMPLE.read_text())
        for patch in [dict(repairs=-1),dict(repairs=True),dict(repairs=33),dict(allow=[]),
                      dict(subject=dict(q['subject'],mandatory=[True])),
                      dict(subject=dict(q['subject'],actions=[[0,1,2,4]]))]:
            with self.assertRaises(ValueError):
                graph.ask_spec(dict(q,**patch))
        g=questions_worker.workspace({},'recursive')
        k=g.add(graph.ask_spec(q))
        g.run(10)
        self.assertNotIn('answer',g.nodes[k])
        result=g.run(3000)
        self.assertEqual(result['work'],sum(result['ledger'].values()))
        self.assertTrue(g.nodes[k]['answer']['value'])
        first=g.nodes[k]['needs'][0]
        changed=g.add(graph.ask_spec(dict(q,allow=[[0]]*4)))
        g.run(3000)
        self.assertEqual(g.nodes[changed]['needs'][0],first)
        self.assertTrue(g.nodes[changed]['answer']['value'])
        graph.check(g.d)

    def test_no_feature_and_incompatible_replies(self):
        g=questions_worker.workspace({},'recursive')
        q=dict(kind='stability',subject=dict(features=[[0,0]],actions=[[1,0]],mandatory=[0]),
               allow=[[1],[2]])
        k=g.add(graph.ask_spec(q))
        g.run(4000)
        self.assertFalse(g.nodes[k]['answer']['value'])
        self.assertTrue(g.nodes[k]['answer']['policy']['impossible'])
