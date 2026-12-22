"""The boundary proves integer covers itself. Bad certificates may be declined but can never change a value."""
import json
from pathlib import Path
import random
from tempfile import TemporaryDirectory
import unittest
from unittest import mock

import questions_worker as worker
import solve
from boundary import certificate as CERT
from boundary.session import Session, evaluate, verify_log
from boundary.convert import to_v114
from shape import kernel
from shape.programs import DIRECT


def mission(term, **parameters):
    return dict(schema='psolver-v185', kind='evaluate', parameters=parameters, term=term)


def cert(*tree):
    return dict(kind=CERT.KIND, tree=list(tree))


def direct(m):
    """Plain Python enumeration. It shares no code with the kernel or the checker."""
    head, rest = m['term'].split('(', 1)
    name, low, high, tail = rest[:-1].split(';')
    span = range(eval(low), eval(high)+1)
    body, guard = tail.split('|')
    env = dict(if_=lambda c, a, b: a if c else b, abs=abs)
    # if_ is lazy in the language. The generator only uses total branches.
    rows = [(eval(guard, env, {name: i}), eval(body, env, {name: i}) if body else 0) for i in span]
    kept = [v for g, v in rows if g]
    return dict(count=lambda: len(kept), total=lambda: sum(kept), exists=lambda: bool(kept),
                forall=lambda: len(kept) == len(rows), minimum=lambda: min(kept, default=None),
                maximum=lambda: max(kept, default=None))[head]()


def number(rng, depth):
    if depth == 0 or rng.random() < .2:
        return rng.choice(['i', 'i', str(rng.randrange(-6, 9))])
    a, b = number(rng, depth-1), number(rng, depth-1)
    return rng.choice([f'({a}+{b})', f'({a}-{b})', f'({a}*{b})', f'({a}%{rng.randrange(1, 9)})',
                       f'({a}//{rng.randrange(1, 9)})', f'abs({a})', f'({a}**2)', f'(-{a})',
                       f'({a}//(abs({b})+1))', f'if_({a}<{b},{a},{b})'])


def predicate(rng, depth):
    a, b = number(rng, 1), number(rng, 1)
    if depth and rng.random() < .5:
        x, y = predicate(rng, depth-1), predicate(rng, depth-1)
        return rng.choice([f'({x} and {y})', f'({x} or {y})', f'(not {x})'])
    return f'({a}{rng.choice(["<", "<=", ">", ">=", "==", "!="])}{b})'


def draw(rng):
    op = rng.choice(['count', 'total', 'minimum', 'maximum', 'exists', 'forall'])
    low = rng.randrange(-9, 5)
    high = low+rng.randrange(-1, 45)
    body = number(rng, 2) if op in ('total', 'minimum', 'maximum') else ''
    guard = predicate(rng, 1)
    m = mission(f'{op}(i,integers({low},{high}),'+(body+',' if body else '')+guard+')')
    return m, direct(dict(term=f'{op}(i;{low};{high};{body}|{guard})'))


def corrupt(rng, tree):
    tree = json.loads(json.dumps(tree))
    for _ in range(rng.randrange(1, 4)):
        i = rng.randrange(len(tree)+1)
        new = rng.choice([0, ['cut', rng.randrange(-2, 50)], ['stride', rng.randrange(-2, 12)]])
        action = rng.randrange(3)
        if action == 0:
            tree.insert(i, new)
        elif i < len(tree):
            tree[i:i+1] = [new] if action == 1 else []
    return tree


class Soundness(unittest.TestCase):
    def test_random_covers_and_corruptions_against_enumeration(self):
        rng = random.Random(90210)
        accepted = damaged = survived = compared = 0
        for _ in range(4000):
            m, truth = draw(rng)
            r = kernel.attempt(m, DIRECT, 200000)
            if r['status'] != 'candidate':
                continue
            proof = r['evidence']['certificate']
            value = CERT.prove(m, proof)
            self.assertEqual((type(value), value), (type(truth), truth), m)
            self.assertEqual(value, r['answer'])
            accepted += 1
            if accepted % 40 == 0:
                e = evaluate(to_v114(m), {}, 10**6)
                self.assertEqual((e['status'], e['value']), ('done', truth), m)
                compared += 1
            for _ in range(4):
                tree = corrupt(rng, proof['tree'])
                if tree == proof['tree']:
                    continue
                damaged += 1
                try:
                    value = CERT.prove(m, cert(*tree))
                except CERT.Rejected:
                    continue
                survived += 1           # a different valid cover must still give the true value
                self.assertEqual((type(value), value), (type(truth), truth), (m, tree))
        self.assertGreater(accepted, 1500)
        self.assertGreater(damaged, 5000)
        self.assertGreater(survived, 50)
        self.assertGreater(compared, 30)

    def test_random_trees_without_the_engine(self):
        rng = random.Random(77)
        seen = 0
        for _ in range(4000):
            m, truth = draw(rng)
            tree = [['stride', rng.randrange(2, 9)]]+[0]*rng.randrange(1, 12)
            try:
                value = CERT.prove(m, cert(*tree))
            except CERT.Rejected:
                continue
            seen += 1
            self.assertEqual((type(value), value), (type(truth), truth), (m, tree))
        self.assertGreater(seen, 50)

    def test_malformed_and_out_of_scope(self):
        good = mission('total(i,integers(0,9),i%2)')
        self.assertEqual(CERT.prove(good, cert(['stride', 2], 0, 0)), 5)
        for bad in (None, [], {}, dict(kind='x', tree=[0]), dict(kind=CERT.KIND, tree=[0], value=5), cert(), cert(0),
                    cert(['stride', 2], 0), cert(['stride', 2], 0, 0, 0), cert(['stride', 2.0], 0, 0),
                    cert(['stride', True], 0), cert(['cut', 0], 0, 0), cert(['cut', 10], 0, 0), cert(['jump', 2], 0, 0),
                    cert(False), cert('0'), cert(*[0]*(CERT.MAX_NODES+1))):
            with self.assertRaises(CERT.Rejected):
                CERT.prove(good, bad)
        for term in ('count(i,integers(0,5),0<=i<=5)', 'total(i,integers(0,None),0)', 'total(i,integers(0,5),i/2)',
                     'total(i,integers(0,5),1//(i-9))', 'total(i,integers(0,5),1%i)', 'total(i,integers(0,5),2**i)',
                     'minimum(i,integers(5,0),i)', 'minimum(i,integers(0,5),i,i>9)', 'total(abs,integers(0,5),abs)',
                     'total(i,integers(0,5),i)+1', 'total(i,integers(0,5),i==i)', 'count(i,integers(0,5),i)',
                     'total(i,integers(0,5),total(j,integers(0,i),1))', 'count(i,integers(0,5),True==True)',
                     'total(i,integers(0,5),1.0)', 'total(i,integers(0,5),i**400)'):
            with self.assertRaises(CERT.Rejected, msg=term):
                CERT.prove(mission(term), cert(0))
        with self.assertRaises(CERT.Rejected):
            CERT.prove(mission('total(i,integers(0,n),i)', n=True), cert(0))

    def test_power_sums_at_scale(self):
        n = 10**15
        self.assertEqual(CERT.prove(mission('total(i,integers(1,n),i**3)', n=n), cert(0)), (n*(n+1)//2)**2)
        self.assertIs(CERT.prove(mission('forall(i,integers(5,1),i==0)'), cert()), True)
        deep = cert(*[x for _ in range(4000) for x in (['cut', 1], 0)], 0)
        self.assertEqual(CERT.prove(mission('count(i,integers(1,9000))'), deep), 9000)


BIG = mission('total(i,integers(-3,900000000),(99*i**2)%693)')
VALUE = 178200000792
PROOF = cert(['stride', 7], *[0]*7)


class Grading(unittest.TestCase):
    def test_proof_settles_an_infeasible_claim(self):
        s = Session(BIG, budget=1)
        self.assertEqual(s.submit(VALUE, PROOF), dict(status='pass', basis='certificate'))
        self.assertTrue(verify_log(s.log))
        self.assertEqual(s.log[0]['args']['certificate'], PROOF)
        s = Session(BIG, budget=1)
        self.assertEqual(s.submit(VALUE+1, PROOF), dict(status='fail', basis='certificate'))
        self.assertEqual(s.submissions, 1)

    def test_bad_proof_falls_back_and_never_grades(self):
        s = Session(BIG, budget=1)
        r = s.submit(VALUE, cert(0))
        self.assertEqual(r['status'], 'undecided')
        self.assertIn('varies', r['certificate_rejected'])
        s = Session(mission('total(i,integers(0,9),i%2)'), budget=1)
        self.assertEqual(s.submit(5, dict(tree=[[]]))['status'], 'pass')

    def test_hidden_reference_keeps_authority(self):
        s = Session(BIG, budget=1, reference=1)
        self.assertEqual(s.submit(VALUE, PROOF), dict(status='fail'))


class Learning(unittest.TestCase):
    """No reference is supplied and enumeration is out of reach throughout."""
    def setUp(self):
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.db = Path(d.name)/'job.db'
        self.path = self.db.with_suffix('.json')

    def job(self, m, mode='hub', research=18000):
        self.path.write_text(json.dumps(m))
        with worker.Session(self.db) as s:
            r = s.process(self.path, 20000, mode=mode, research=research, details=True)
            return r, s.workspace()['methods']

    def test_method_is_kept_and_reused(self):
        r, methods = self.job(BIG)
        self.assertEqual((r['status'], r['evidence'], r['answer']), ('solved', 'certified', VALUE))
        self.assertEqual(len(methods), 1)
        self.assertNotIn('"tree"', json.dumps(r))
        later = mission('total(i,integers(2,700000001),(154*i**2)%1078)')
        n = 700000001
        per = [(154*i*i) % 1078 for i in range(7)]
        truth = sum(((n-a)//7-(1-a)//7)*per[a] for a in range(7))
        r, _ = self.job(later, 'hub-frozen', 0)
        self.assertEqual((r['status'], r['evidence'], r['answer']), ('solved', 'certified', truth))
        shape = next(x for x in r['report']['routes'] if x['name'] == 'shape')
        self.assertEqual(shape['evidence']['method'], methods[0]['id'])

    def test_rejected_proof_teaches_nothing(self):
        with mock.patch.object(kernel, 'CERTIFICATE', 'forged'):
            r, methods = self.job(BIG)
        self.assertEqual((r['status'], methods), ('undecided', []))
        route = next(x for x in r['report']['routes'] if x['name'] == 'shape')
        self.assertEqual(route['certificate_rejected'], 'unknown certificate')

    def test_one_shot_and_previous_worker(self):
        self.path.write_text(json.dumps(BIG))
        r = solve.run(self.path, 20000)
        self.assertEqual((r['status'], r['evidence_kind']), ('solved', 'certified'))
        r, _ = self.job(mission('total(i,integers(1,900000000),i%7)'), 'full')
        self.assertEqual((r['status'], r['evidence']), ('solved', 'certified'))


if __name__ == '__main__':
    unittest.main()
