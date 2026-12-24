"""The step prover (engine/prover.py), its witness library, and the router's first look (engine/router.py)."""
import json
from pathlib import Path
import random
import sys
from tempfile import TemporaryDirectory
import unittest

import questions_worker as worker  # noqa: F401  (puts engine/ on the path)
import prover
import solve
from boundary import steps as K
from tests.test_certificate import mission

ROOT = Path(__file__).resolve().parents[1]


def checked(term):
    proof, value, log = prover.prove_claim(term)
    if proof is None:
        return None, log
    r = K.check(dict(term=term, parameters={}), proof)
    return (r['value'] if r['ok'] else 'rejected'), log


class MixedClaims(unittest.TestCase):
    def test_witnesses_splits_and_counterexamples(self):
        for term, truth in [
                ('forall(a,integers(None,None),exists(b,integers(None,None),b*b>a))', True),
                ('forall(n,integers(None,None),exists(k,integers(None,None),n**3-n==6*k))', True),
                ('exists(x,integers(None,None),forall(y,integers(None,None),x*x<=y*y))', True),
                ('forall(n,integers(None,None),exists(k,integers(None,None),n*n==2*k))', False),
                ('forall(n,integers(None,None),exists(m,integers(None,None),m>n and m%2==0))', True)]:
            with self.subTest(term=term):
                value, log = checked(term)
                self.assertEqual(value, truth, log[-3:])

    def test_a_split_by_residue_when_no_polynomial_fits(self):
        value, log = checked('forall(n,integers(None,None),exists(k,integers(None,None),n*(n+1)==2*k))')
        self.assertTrue(value)
        self.assertIn(('residues', 'n mod 2'), log)

    def test_wrong_witnesses_are_refuted_on_the_grid(self):
        value, log = checked('forall(a,integers(None,None),forall(b,integers(None,None),'
                             'exists(c,integers(None,None),c>=a and c>=b)))')
        self.assertTrue(value)
        self.assertTrue(any(k == 'refuted witness' for k, _ in log))

    def test_mixed_quantifiers_are_detected(self):
        self.assertTrue(prover.mixed(mission('forall(a,integers(None,None),exists(b,integers(None,None),b>a))')))
        self.assertFalse(prover.mixed(mission('forall(a,integers(None,None),forall(b,integers(None,None),a*a+b*b>=0))')))
        self.assertFalse(prover.mixed(mission('forall(n,integers(None,None),(n*n-n)%2==0)')))


class Library(unittest.TestCase):
    def test_a_template_reaches_numbers_the_search_cannot(self):
        lib = prover.Library()
        for c in (2, -3, 4, -5, 6):
            proof, value, log = prover.prove_claim(
                f'exists(x,integers(None,None),forall(y,integers(None,None),y*y-{2*c}*y+x>=0))', library=lib)
            self.assertTrue(value)
        big = 'exists(x,integers(None,None),forall(y,integers(None,None),y*y-90*y+x>=0))'
        self.assertIsNone(prover.prove_claim(big)[0])
        proof, value, log = prover.prove_claim(big, library=prover.Library.load(lib.export()))
        self.assertTrue(value)
        self.assertIn(('witness', '2025'), log)
        self.assertEqual(K.check(dict(term=big, parameters={}), proof)['value'], True)

    def test_a_single_instance_predicts_nothing(self):
        lib = prover.Library()
        prover.prove_claim('exists(x,integers(None,None),forall(y,integers(None,None),y*y-6*y+x>=0))', library=lib)
        phi = prover.S.translate('exists(x,integers(None,None),forall(y,integers(None,None),y*y-4*y+x>=0))')
        self.assertEqual(lib.predict(phi), [])

    def test_stored_libraries_are_validated(self):
        lib = prover.Library()
        prover.prove_claim('forall(x,integers(None,None),exists(y,integers(None,None),x+y==3))', library=lib)
        prover.check_library(lib.export())
        with self.assertRaises(ValueError):
            prover.check_library({'k': [[['1'], [[['v0', -1]], '1']]]})


class Engine(unittest.TestCase):
    def run_mission(self, term, budget=1_000_000):
        with TemporaryDirectory() as d:
            path = Path(d)/'m.json'
            path.write_text(json.dumps(mission(term)))
            return solve.run(path, budget, max_submissions=1)

    def test_the_prover_route_certifies_a_mixed_claim(self):
        r = self.run_mission('forall(n,integers(None,None),exists(k,integers(None,None),n**3-n==6*k))')
        self.assertEqual((r['status'], r['answer'], r['solved_by'], r['evidence_kind']),
                         ('solved', True, 'prover', 'certified'))

    def test_the_first_look_answers_cheap_computations(self):
        with TemporaryDirectory() as d:
            path = Path(d)/'m.json'
            path.write_text(json.dumps(dict(schema='psolver-v185', kind='evaluate', parameters={}, term='(7**999)%1000')))
            r = solve.run(path, 1_000_000, reference=143, max_submissions=1)
        self.assertEqual((r['status'], r['answer'], r['solved_by']), ('solved', 143, 'evaluate-first'))

    def test_the_hub_learns_templates_online(self):
        with TemporaryDirectory() as d:
            db, path = Path(d)/'s.db', Path(d)/'m.json'
            last = None
            for c in (2, -3, 4, -5, 40):
                path.write_text(json.dumps(mission(
                    f'exists(x,integers(None,None),forall(y,integers(None,None),y*y-{2*c}*y+x>=0))')))
                with worker.Session(db) as s:
                    last = s.process(path, 1_000_000, mode='hub', research=4_000_000, details=True)
            with worker.Session(db) as s:
                library = s.read()[1]['prover']['library']
        self.assertEqual((last['status'], last['answer']), ('solved', True))
        row = next(x for x in last['report']['routes'] if x['name'] == 'prover')
        # The witness library learns from every proof; at c = 40 the learned proof template already writes the
        # proof (with the witness 1600) before any search, so the library's prediction is not needed.
        self.assertEqual(row['evidence']['replay']['source'], 'template')
        self.assertTrue(library)


if __name__ == '__main__':
    unittest.main()


import replay  # noqa: E402


def dominate(s, t):
    return (f'forall(a,integers(None,None),forall(b,integers(None,None),exists(c,integers(None,None),'
            f'c>=a+{s} and c>=b+{t})))')


def check_of(term, count=None):
    def check(proof):
        if count is not None:
            count.append(1)
        return K.check(dict(term=term, parameters={}), proof)
    return check


class Templates(unittest.TestCase):
    def test_a_proof_survives_renaming_and_the_round_trip(self):
        term = 'forall(n,integers(None,None),exists(k,integers(None,None),(n+5)**3-(n+5)==6*k))'
        proof = prover.prove_claim(term)[0]
        c = replay.canonical(proof, replay.names_of(prover.S.translate(term)))
        self.assertTrue(K.check(dict(term=term, parameters={}), c)['ok'])
        skeleton, slots = replay.split(c)
        again, holes = replay.build(replay.tuple_of(json.loads(json.dumps(skeleton))), slots)
        self.assertEqual(holes, {})
        self.assertTrue(K.check(dict(term=term, parameters={}), again)['ok'])

    def test_a_template_writes_a_proof_with_no_search(self):
        T = replay.Templates()
        for c in (2, -3, 4):
            term = f'exists(x,integers(None,None),forall(y,integers(None,None),y*y-{2*c}*y+x>=0))'
            T.learn(term, prover.prove_claim(term)[0])
        term = 'exists(x,integers(None,None),forall(y,integers(None,None),y*y-120*y+x>=0))'
        got = replay.replay(term, T, check_of(term), 10**5)
        self.assertEqual((got['source'], got['value'], got['checks']), ('template', True, 1))
        self.assertLess(got['work'], 100)

    def test_a_rejected_step_is_repaired_and_the_rest_kept(self):
        T = replay.Templates()
        for s, t in ((4, 2), (5, 3), (6, 1)):
            T.learn(dominate(s, t), prover.prove_claim(dominate(s, t))[0])
        term = dominate(60, 25)
        self.assertIsNone(prover.prove_claim(term, work=200_000)[0])     # out of the search's reach
        got = replay.replay(term, T, check_of(term), 200_000)
        self.assertEqual(got['value'], True)
        self.assertIn(got['source'], ('template', 'repaired'))
        self.assertLess(got['work'], 20_000)
        self.assertTrue(K.check(dict(term=term, parameters={}), got['proof'])['ok'])

    def test_repair_starts_at_the_failing_step(self):
        term = 'forall(n,integers(None,None),exists(k,integers(None,None),n*n+15*n==2*k))'
        proof = replay.canonical(prover.prove_claim(term)[0])
        bad = json.loads(json.dumps(proof))
        target = next(st for st in bad['steps'] if st['by'] == 'witness')
        target['use']['term'] = '7'
        r = K.check(dict(term=term, parameters={}), bad)
        self.assertEqual(r['step'], target['id'])
        fixer = replay.Repairer(10**5)
        fixed = fixer.reprove(bad['steps'], target['id'])
        self.assertTrue(K.check(dict(term=term, parameters={}), dict(kind='steps/v1', steps=fixed))['ok'])
        kept = [st for st in bad['steps'] if st['id'] != target['id'] and st in fixed]
        self.assertTrue(kept)

    def test_premise_statements_follow_from_the_claim(self):
        term = 'forall(n,integers(None,None),exists(k,integers(None,None),n*n+15*n==2*k))'
        proof = replay.canonical(prover.prove_claim(term)[0])
        broken = json.loads(json.dumps(proof))
        for st in broken['steps'][:-1]:
            st['show'] = ['true']                 # every statement but the claim's is lost
        replay.derive(broken['steps'], {})
        self.assertEqual([st['show'] for st in broken['steps'] if st['by'] != 'compute'],
                         [st['show'] for st in proof['steps'] if st['by'] != 'compute'])

    def test_stored_templates_are_validated(self):
        T = replay.Templates()
        term = 'forall(x,integers(None,None),exists(y,integers(None,None),x+y==3))'
        T.learn(term, prover.prove_claim(term)[0])
        replay.check_store(T.export())
        bad = T.export()
        next(iter(bad.values()))[0]['rows'] = 'x'
        with self.assertRaises(ValueError):
            replay.check_store(bad)

    def test_the_hub_learns_proof_templates(self):
        with TemporaryDirectory() as d:
            db, path = Path(d)/'s.db', Path(d)/'m.json'
            for c in (3, -4, 5):
                path.write_text(json.dumps(mission(
                    f'forall(n,integers(None,None),exists(k,integers(None,None),n*n+{2*c+1}*n==2*k))')))
                with worker.Session(db) as s:
                    last = s.process(path, 1_000_000, mode='hub', research=4_000_000, details=True)
            with worker.Session(db) as s:
                stored = s.read()[1]['prover']['templates']
        self.assertEqual((last['status'], last['answer']), ('solved', True))
        row = next(x for x in last['report']['routes'] if x['name'] == 'prover')
        self.assertEqual(row['evidence']['replay']['source'], 'template')
        self.assertNotIn('steps_proof', row)
        self.assertEqual(sum(len(t['rows']) for ts in stored.values() for t in ts), 3)


import lemmas as LM  # noqa: E402


class Lemmas(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.lib = LM.Library()
        term = dominate(4, 2)
        cls.n = cls.lib.harvest(prover.prove_claim(term)[0], term)

    def test_harvest_keeps_hard_facts_and_their_smaller_forms(self):
        found = {e.export()['q'] for e in self.lib.entries}
        self.assertIn('a**2 - a', found)                     # from a**2 + b**2 - a >= 0, with b = 0
        for e in self.lib.entries:
            r = K.check(dict(term=prover.to_term(e.formula), parameters={}), dict(kind='steps/v1', steps=e.steps))
            self.assertTrue(r['ok'], e.export()['q'])

    def test_a_lemma_reaches_a_shape_never_seen(self):
        term = ('forall(a,integers(None,None),forall(b,integers(None,None),forall(d,integers(None,None),'
                'forall(e,integers(None,None),forall(f,integers(None,None),a*a+b*b+d*d+e*e+f*f>=a-b+d+e-f)))))')
        proof, value, log = prover.prove_claim(term, lemmas=self.lib)
        self.assertEqual(K.check(dict(term=term, parameters={}), proof)['value'], True)
        self.assertIn(('lemma', 'a**2 - a'), log)
        self.assertLess(next(d for k, d in log if k == 'work'), 50_000)

    def test_lemmas_inside_a_witness_proof(self):
        term = 'forall(a,integers(None,None),exists(c,integers(None,None),c>=a+3 and c>=3-a))'
        proof, value, log = prover.prove_claim(term, lemmas=self.lib)
        self.assertEqual(K.check(dict(term=term, parameters={}), proof)['value'], True)
        self.assertTrue(any(k == 'lemma' for k, _ in log))

    def test_stored_lemmas_are_validated(self):
        LM.check_store(self.lib.export())
        bad = self.lib.export()
        bad[0]['names'] = ['not a name']
        with self.assertRaises(ValueError):
            LM.check_store(bad)

    def test_the_hub_learns_and_uses_lemmas(self):
        with TemporaryDirectory() as d:
            db, path = Path(d)/'s.db', Path(d)/'m.json'
            for term in (dominate(4, 2), 'forall(a,integers(None,None),exists(c,integers(None,None),c>=a+3 and c>=3-a))'):
                path.write_text(json.dumps(mission(term)))
                with worker.Session(db) as s:
                    last = s.process(path, 1_000_000, mode='hub', research=4_000_000, details=True)
            with worker.Session(db) as s:
                stored = s.read()[1]['prover']['lemmas']
        self.assertEqual((last['status'], last['answer']), ('solved', True))
        row = next(x for x in last['report']['routes'] if x['name'] == 'prover')
        self.assertIn('a**2 - a', row['evidence']['lemmas_used'])
        self.assertIn('a**2 - a', [e['q'] for e in stored])


import tactics as TT  # noqa: E402
import learn as LN  # noqa: E402


def kernel(term, proof):
    return K.check(dict(term=term, parameters={}), proof)


class Tactics(unittest.TestCase):
    def test_programs_are_validated(self):
        TT.check(TT.DEFAULT)
        bad = json.loads(json.dumps(TT.DEFAULT))
        bad['ge'].append({'move': 'witness'})                      # a move for another kind of goal
        with self.assertRaises(ValueError):
            TT.check(bad)

    def test_a_pool_move_reaches_what_the_default_cannot(self):
        term = ('forall(n,integers(0,None),not ((n <= 9) and ((3740 + n) % 18 == 0)) or (n == 4))')
        self.assertIsNone(prover.prove_claim(term, work=50_000)[0])
        prog = json.loads(json.dumps(TT.DEFAULT))
        prog['or'].insert(0, {'move': 'decide'})
        prog['eq'].insert(0, {'move': 'enumerate'})
        proof, value, log = prover.prove_claim(term, work=50_000, program=TT.check(prog))
        self.assertEqual(kernel(term, proof)['value'], True)

    def test_a_guard_keeps_a_move_off_other_goals(self):
        prog = json.loads(json.dumps(TT.DEFAULT))
        prog['or'].insert(0, {'move': 'decide', 'when': {'max_vars': 0}})
        term = 'forall(n,integers(0,None),not ((n <= 9) and ((3740 + n) % 18 == 0)) or (n == 4))'
        self.assertIsNone(prover.prove_claim(term, work=50_000, program=TT.check(prog))[0])

    def test_contradiction_from_two_equations(self):
        term = 'forall(a,integers(None,None),forall(b,integers(None,None),not ((a == 2*b) and (a == 2*b + 1)) or (a == 7)))'
        prog = json.loads(json.dumps(TT.DEFAULT))
        prog['pre'].insert(0, {'move': 'contradiction'})
        prog['or'].insert(0, {'move': 'decide'})
        proof, value, log = prover.prove_claim(term, work=50_000, program=TT.check(prog))
        self.assertEqual(kernel(term, proof)['value'], True)


class Learning(unittest.TestCase):
    PROBLEMS = [dict(term='forall(n,integers(0,None),not ((n <= 9) and ((3740 + n) % 18 == 0)) or (n == 4))',
                     expected=True),
                dict(term='forall(n,integers(0,None),not ((n % 5) == 3) or (((2*n) % 5) == 1))', expected=True),
                dict(term='forall(x,integers(None,None),not (3*x + 2 == 11) or (x == 3))', expected=True)]

    def test_learning_keeps_only_changes_that_help(self):
        r = LN.learn(TT.DEFAULT, self.PROBLEMS, self.PROBLEMS[:1], kernel, rounds=12, seed=1, budget=20_000,
                     seconds=2.0)
        self.assertGreater(r['train'], r['history'][0]['train'])
        self.assertTrue(all(h['kept'] for h in r['history'][1:] if h.get('kept')))
        again = LN.evaluate(r['program'], self.PROBLEMS, kernel, 20_000, 2.0)
        self.assertEqual(again['solved'], r['train'])
        self.assertEqual(again['wrong'], 0)

    def test_proposals_are_valid_programs(self):
        import random
        rng = random.Random(0)
        for _ in range(200):
            p, what = LN.propose(TT.DEFAULT, dict(failed={'or': 3}), LN.PROPOSER, rng)
            if p is not None:
                TT.check(p)

    def test_online_promotes_after_wins_and_drops_after_a_loss(self):
        d = LN.initial()
        LN.online(d, dict(failed={'or': 5}))
        self.assertIsNotNone(d['candidate'])
        cand = d['candidate']['program']
        win = dict(current=dict(ok=False, work=100), candidate=dict(ok=True, work=50, conclusive=True))
        LN.online(d, win)
        LN.online(d, win)
        self.assertEqual(d['program'], cand)
        LN.check_state(d)
        before = d['program']
        loss = dict(current=dict(ok=True, work=10), candidate=dict(ok=False, work=10, conclusive=True))
        LN.online(d, loss)
        self.assertEqual(d['program'], before)
        self.assertTrue(any(h.startswith('dropped') for h in d['history']))
