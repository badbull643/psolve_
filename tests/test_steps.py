"""The step checker (boundary/steps.py) and the converter from box covers (harness/steps/chains.py)."""
import copy
from pathlib import Path
import random
import sys
import unittest

import questions_worker as worker  # noqa: F401  (puts engine/ on the path)
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'harness'/'steps'))
import chains                     # noqa: E402
import claim_deep
import claims
from boundary import steps as S
from inquiry.spaces import statement
from psolve.base_objects import Arena
from psolve.universal_discovery import Meter
from tests.test_certificate import mission

CLAIMS = [
    ('forall(a,integers(0,None),forall(b,integers(0,None),a**4+b**4>=a**3*b+a*b**3))', True),
    ('forall(a,integers(None,None),forall(b,integers(None,None),forall(c,integers(None,None),'
     'a*a+b*b+c*c+1>=a*b+b*c+c*a)))', True),
    ('exists(x,integers(None,None),exists(y,integers(None,None),3*x*x-5*y*y==2))', False),
    ('forall(a,integers(1,None),forall(b,integers(1,a),a**3>=b**3))', True),
    ('forall(a,integers(0,None),forall(b,integers(0,None),a**3+b**3+5>=6*a*b))', False),
    ('forall(a,integers(0,None),forall(b,integers(0,None),forall(c,integers(0,None),'
     '(a+b)*(b+c)*(c+a)>=8*a*b*c)))', True),
    ('forall(n,integers(None,None),(6*n**5-6*n)%10==0)', True),
    ('forall(n,integers(0,None),(n*n+1)%5!=0)', False),
    ('exists(n,integers(None,None),(n*n)%4==3)', False),
    ('forall(x,integers(0,None),forall(y,integers(0,None),(2*x*x+y*y)%8!=5))', True),
]


def certificate(term, cap=400000):
    m = Meter(cap)
    tree = claims.search(statement(Arena(m), mission(term)), m, {}, claims.default, deep=claim_deep.settings(None))[1]
    return dict(kind=claims.KIND, tree=tree)


def M(term):
    return dict(term=term, parameters={})


class Kernel(unittest.TestCase):
    def test_a_short_proof(self):
        proof = dict(kind=S.KIND, steps=[
            dict(id='s1', show=['ge', 'a**2+b**2-2*a*b'], by='combine', use={'squares': [['1', 'a-b']]}),
            dict(id='s2', show=['forall', 'b', None, None, ['ge', 'a**2+b**2-2*a*b']], by='generalize', **{'from': ['s1']}),
            dict(id='s3', show=['forall', 'a', None, None, ['forall', 'b', None, None, ['ge', 'a**2+b**2-2*a*b']]],
                 by='generalize', **{'from': ['s2']})])
        term = 'forall(a,integers(None,None),forall(b,integers(None,None),a**2+b**2>=2*a*b))'
        self.assertEqual(S.check(M(term), proof), dict(ok=True, value=True, steps=3))
        proof['steps'][0]['use'] = {'squares': [['1', 'a+b']]}
        r = S.check(M(term), proof)
        self.assertFalse(r['ok'])
        self.assertEqual(r['step'], 's1')
        self.assertIn('a*b', r['why'])

    def test_a_false_step_gets_a_witness(self):
        step = dict(id='s1', given=[['ge', 'a']], show=['ge', 'a**2-3*a'], by='combine')
        r = S.check(M('forall(a,integers(0,None),a**2>=3*a)'), dict(kind=S.KIND, steps=[step]))
        self.assertFalse(r['ok'])
        a = r['witness']['a']
        self.assertTrue(a >= 0 and a*a < 3*a)

    def test_freshness_and_ranges(self):
        c = S.Checker()
        c._given = []
        c.check(dict(id='p', given=[['ge', 'x']], show=['ge', 'x'], by='hyp'))
        with self.assertRaises(S.Bad):        # x appears in a hypothesis, so it cannot be generalized
            c.check(dict(id='q', given=[['ge', 'x']], show=['forall', 'x', '0', None, ['ge', 'x']], by='generalize',
                         **{'from': ['p']}))
        c.check(dict(id='f', show=['forall', 'x', '0', None, ['ge', 'x']], by='generalize', **{'from': ['p']}))
        with self.assertRaises(S.Bad):        # -1 is outside the range
            c.check(dict(id='g', show=['ge', '-1'], by='instance', **{'from': ['f']}, use={'term': '-1'}))

    def test_integer_rules(self):
        c = S.Checker()
        c._given = []
        c.check(dict(id='a', given=[['ge', '3*q+2']], show=['ge', '3*q+2'], by='hyp'))
        c.check(dict(id='b', given=[['ge', '3*q+2']], show=['ge', 'q'], by='divide', **{'from': ['a']}, use={'k': 3}))
        with self.assertRaises(S.Bad):
            c.check(dict(id='c', given=[['ge', '3*q+2']], show=['ge', 'q-1'], by='divide', **{'from': ['a']},
                         use={'k': 3}))
        c.check(dict(id='d', show=['ne', '6*x+9*y+4'], by='congruence', use={'k': 3}))
        with self.assertRaises(S.Bad):
            c.check(dict(id='e', show=['ne', '6*x+9*y+3'], by='congruence', use={'k': 3}))

    def test_division_is_translated_by_its_definition(self):
        f = S.translate('forall(n,integers(None,None),(n*n)%3!=2)')
        self.assertEqual(S.text(f), ['forall', 'n', None, None, ['forall', 'quo1', None, None, ['forall', 'rem1', '0', '2',
                                     ['implies', ['eq', '-n**2 + 3*quo1 + rem1'], ['ne', 'rem1 - 2']]]]])
        self.assertIsNone(S.translate('forall(n,integers(1,None),n%n==0)'))     # only constant divisors
        g = S.translate('forall(quo1,integers(0,None),quo1//2>=0)')             # fresh names avoid the claim's own
        self.assertNotIn('quo1', S.free(g[4]) - {'quo1'})
        self.assertEqual(g[4][1], 'quo2')

    def test_amgm(self):
        c = S.Checker()
        c._given = []
        G = [['ge', 'a'], ['ge', 'b']]
        c.check(dict(id='m', given=G, show=['ge', 'a**2+b**2-2*a*b'], by='amgm',
                     use={'terms': [['1/2', 'a**2'], ['1/2', 'b**2']], 'target': 'a*b', 'scale': '2'}))
        with self.assertRaises(S.Bad):        # weights must average to the target
            c.check(dict(id='n', given=G, show=['ge', 'a**2+b**2-2*a**2*b'], by='amgm',
                         use={'terms': [['1/2', 'a**2'], ['1/2', 'b**2']], 'target': 'a**2*b', 'scale': '2'}))
        # Without signs: fine when every weighted term has even exponents (a**2 + b**2 >= 2|ab| >= 2ab) ...
        c.check(dict(id='o', show=['ge', 'a**2+b**2-2*a*b'], by='amgm',
                     use={'terms': [['1/2', 'a**2'], ['1/2', 'b**2']], 'target': 'a*b', 'scale': '2'}))
        with self.assertRaises(S.Bad):        # ... but an odd exponent needs the variable known nonnegative
            c.check(dict(id='p', show=['ge', 'a**3+a*b**2-2*a**2*b'], by='amgm',
                         use={'terms': [['1/2', 'a**3'], ['1/2', 'a*b**2']], 'target': 'a**2*b', 'scale': '2'}))
        c.check(dict(id='q', given=[['ge', 'a']], show=['ge', 'a**3+a*b**2-2*a**2*b'], by='amgm',
                     use={'terms': [['1/2', 'a**3'], ['1/2', 'a*b**2']], 'target': 'a**2*b', 'scale': '2'}))


class Converter(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.proofs = []
        for term, truth in CLAIMS:
            proof, why = chains.convert(mission(term), certificate(term))
            cls.proofs.append((term, truth, proof, why))

    def test_every_claim_converts_and_checks(self):
        for term, truth, proof, why in self.proofs:
            self.assertIsNotNone(proof, (term, why))
            r = S.check(mission(term), proof)
            self.assertTrue(r['ok'], (term, r))
            self.assertEqual(r['value'], truth, term)

    def test_corrupted_proofs_never_give_a_wrong_answer(self):
        rng = random.Random(11)
        accepted = 0
        for term, truth, proof, _ in self.proofs:
            ids = [s['id'] for s in proof['steps']]
            for _ in range(300):
                bad = copy.deepcopy(proof)
                st = rng.choice(bad['steps'])
                how = rng.randrange(6)
                if how == 0 and st['show'][0] in ('ge', 'eq', 'ne'):
                    st['show'] = [st['show'][0], st['show'][1]+rng.choice((' - 1', ' + 1', ' - t1', ' + 2*t1'))]
                elif how == 1:
                    st['by'] = rng.choice(['combine', 'hyp', 'compute', 'apart', 'negate', 'divide', 'split'])
                elif how == 2 and st.get('from'):
                    st['from'][rng.randrange(len(st['from']))] = rng.choice(ids)
                elif how == 3 and st.get('use'):
                    key = rng.choice(list(st['use']))
                    v = st['use'][key]
                    st['use'][key] = (v+1 if type(v) is int else '2*('+v+')' if type(v) is str
                                      else v[:-1] if type(v) is list and v else v)
                elif how == 4 and st.get('given'):
                    st['given'].pop(rng.randrange(len(st['given'])))
                else:
                    bad['steps'].remove(st)
                    if not bad['steps']:
                        continue
                r = S.check(mission(term), bad)
                if r['ok']:
                    accepted += 1
                    self.assertEqual(r['value'], truth, (term, st))
        self.assertGreater(accepted, 0)            # some corruptions are harmless, and those may pass


if __name__ == '__main__':
    unittest.main()


class EngineWriter(unittest.TestCase):
    """engine/stepwrite.py writes the proofs itself, with the engine's own statement language and arithmetic."""

    def test_the_engine_writes_proofs_the_boundary_accepts(self):
        import stepwrite
        for term, truth in CLAIMS:
            m = Meter(400000)
            value, tree = claims.search(statement(Arena(m), mission(term)), m, {}, claims.default,
                                        deep=claim_deep.settings(None))
            proof, why = stepwrite.write(term, {}, tree, value)
            self.assertIsNotNone(proof, (term, why))
            r = S.check(mission(term), proof)
            self.assertTrue(r['ok'], (term, r))
            self.assertEqual(r['value'], truth)

    def test_a_learned_allocation_becomes_amgm_steps(self):
        from fractions import Fraction
        import claim_settle
        import stepwrite
        term = 'forall(x,integers(0,None),forall(y,integers(0,None),forall(z,integers(0,None),x**3+y**3+z**3>=3*x*y*z)))'
        third = Fraction(1, 3)
        pattern = ((((2, -1, -1), third), ((-1, 2, -1), third), ((-1, -1, 2), third)),)
        sub = claim_settle.Patterns(pattern)
        claims.OFF.clear()
        claims.SUBSTITUTE.clear()
        claims.SUBSTITUTE['amgm'] = sub
        try:
            m = Meter(400000)
            value, tree = claims.search(statement(Arena(m), mission(term)), m, {}, claims.default,
                                        deep=claim_deep.settings(None))
        finally:
            claims.SUBSTITUTE.clear()
        stepwrite.ALLOCATOR = sub.allocations
        try:
            proof, why = stepwrite.write(term, {}, tree, value)
        finally:
            stepwrite.ALLOCATOR = None
        self.assertIsNotNone(proof, why)
        self.assertIn('amgm', {s['by'] for s in proof['steps']})
        self.assertEqual(S.check(mission(term), proof), dict(ok=True, value=True, steps=len(proof['steps'])))

    def test_the_check_question_reports_the_failing_step(self):
        import stepwrite
        from boundary.session import Session
        term = CLAIMS[0][0]
        m = Meter(400000)
        value, tree = claims.search(statement(Arena(m), mission(term)), m, {}, claims.default,
                                    deep=claim_deep.settings(None))
        proof, _ = stepwrite.write(term, {}, tree, value)
        s = Session(mission(term), budget=10**6)
        self.assertEqual(s.check(proof)['ok'], True)
        bad = copy.deepcopy(proof)
        first = next(st for st in bad['steps'] if st['by'] == 'combine')
        first['show'] = ['ge', first['show'][1]+' - 1']
        r = s.check(bad)
        self.assertFalse(r['ok'])
        self.assertEqual(r['step'], first['id'])
        self.assertIn('witness', r)
        reply = s.submit(True, bad)
        self.assertEqual(reply['status'], 'undecided')
        self.assertEqual(reply['step_report']['step'], first['id'])
        self.assertEqual(s.submit(True, proof)['status'], 'pass')
        self.assertEqual(s.status()['questions'], 2)


class AmgmInTheHub(unittest.TestCase):
    """AM-GM patterns learned from the boundary's reasons, used through step proofs (engine/claim_amgm.py)."""

    SIXTH = 'forall(a,integers(None,None),forall(b,integers(None,None),forall(c,integers(None,None),a**6+b**6+c**6+2>=3*a*a*b*b*c*c)))'

    def test_even_exponents_need_no_sign(self):
        body = ['ge', 'a**6+b**6+c**6-3*a**2*b**2*c**2']
        step = dict(id='m', show=body, by='amgm', use={'terms': [['1/3', 'a**6'], ['1/3', 'b**6'], ['1/3', 'c**6']],
                                                       'target': 'a**2*b**2*c**2', 'scale': '3'})
        c = S.Checker()
        c._given = []
        c.check(step)
        odd = dict(id='n', show=['ge', 'a**3+b**3+c**3-3*a*b*c'], by='amgm',
                   use={'terms': [['1/3', 'a**3'], ['1/3', 'b**3'], ['1/3', 'c**3']], 'target': 'a*b*c', 'scale': '3'})
        with self.assertRaises(S.Bad):        # false for negative values, so it must be refused
            c.check(odd)

    def test_direct_proofs_from_a_rescaled_pattern(self):
        from fractions import Fraction
        import claim_settle
        import stepwrite
        third = Fraction(1, 3)
        cubes = ((((2, -1, -1), third), ((-1, 2, -1), third), ((-1, -1, 2), third)),)
        p = claim_settle.Patterns(claim_settle.scaled(cubes))
        proof = stepwrite.direct(self.SIXTH, {}, p.allocations)
        self.assertEqual(S.check(M(self.SIXTH), proof), dict(ok=True, value=True, steps=5))
        false = 'forall(x,integers(None,None),forall(y,integers(None,None),forall(z,integers(None,None),x**3+y**3+z**3>=3*x*y*z)))'
        self.assertIsNone(stepwrite.direct(false, {}, p.allocations))

    def test_state_is_validated(self):
        import claim_amgm
        d = claim_amgm.initial()
        claim_amgm.check(d)
        d['patterns'] = [[[[1, -1], [1, 2]], [[0, 0], [1, 2]]]]          # weighted offsets do not cancel
        with self.assertRaises(ValueError):
            claim_amgm.check(d)

    def test_the_hub_learns_a_pattern_and_proves_directly(self):
        import json
        from pathlib import Path
        from tempfile import TemporaryDirectory
        import claim_amgm
        import claim_policy
        import questions_worker as qw
        cubes = 'forall(x,integers(0,None),forall(y,integers(0,None),forall(z,integers(0,None),x**3+y**3+z**3>=3*x*y*z)))'
        with TemporaryDirectory() as d:
            db, path = Path(d)/'s.db', Path(d)/'m.json'
            with qw.Session(db) as s:
                with s.db:
                    s.db.execute('BEGIN IMMEDIATE')
                    revision, state, digest = s.read()
                    state.setdefault('claims', claim_policy.initial())['amgm'] = claim_amgm.initial(True)
                    s.save_live(revision, state, digest)
            rows = []
            for term in (cubes, self.SIXTH):
                path.write_text(json.dumps(mission(term)))
                with qw.Session(db) as s:
                    r = s.process(path, 1_000_000, mode='hub', research=4_000_000, details=True)
                rows.append((r, next(x for x in r['report']['routes'] if x['name'] == 'claims')))
            with qw.Session(db) as s:
                learned = s.read()[1]['claims']['amgm']
        self.assertEqual(rows[0][0]['status'], 'solved')
        self.assertTrue(learned['patterns'])
        r, claims_row = rows[1]
        self.assertEqual((r['status'], r['answer']), ('solved', True))
        self.assertTrue(claims_row['evidence'].get('direct'))
        self.assertEqual(claims_row.get('basis'), 'certificate')
