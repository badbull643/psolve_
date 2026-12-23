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
        self.assertEqual(row['evidence']['predicted'], 1)
        self.assertTrue(library)


if __name__ == '__main__':
    unittest.main()
