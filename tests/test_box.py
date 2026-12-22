"""Nested and unbounded claims. The boundary settles each cell itself, so a bad split is declined or harmless."""
import json
from pathlib import Path
import random
from tempfile import TemporaryDirectory
import unittest

import questions_worker as worker  # puts engine/ on the path
import solve
import claims
import claim_policy
from boundary import box, certificate as CERT
from boundary.convert import to_v114
from boundary.session import Session, evaluate
from inquiry.spaces import UNSUPPORTED, statement
from psolve.base_objects import Arena
from psolve.universal_discovery import Exhausted, Meter
from tests.test_certificate import mission

Z = 'integers(None,None)'
N = 'integers(1,None)'
O = 'integers(0,None)'
NAMES = 'abc'


def cert(*tree):
    return dict(kind=box.KIND, tree=list(tree))


def find(m, cap=120000):
    """Return the engine's value and splits, or None when it declines."""
    a = Arena(Meter(10**6))
    try:
        value, tree = claims.search(statement(a, m), Meter(cap), {})
    except (Exhausted, TypeError, *UNSUPPORTED):
        return None
    return value, tree


def number(rng, names, depth):
    if depth == 0 or rng.random() < .2:
        return rng.choice([*names, *names, str(rng.randrange(-5, 8))])
    a, b = number(rng, names, depth-1), number(rng, names, depth-1)
    k = rng.randrange(1, 7)
    return rng.choice([f'({a}+{b})', f'({a}-{b})', f'({a}*{b})', f'({a}%{k})', f'({a}//{k})', f'abs({a})', f'({a}**2)',
                       f'(-{a})', f'({a}%(abs({b})+1))', f'if_({a}<{b},{a},{b})'])


def predicate(rng, names, depth):
    if depth and rng.random() < .55:
        x, y = predicate(rng, names, depth-1), predicate(rng, names, depth-1)
        return rng.choice([f'({x} and {y})', f'({x} or {y})', f'(not {x})'])
    if rng.random() < .3:                       # shapes which are often true or false everywhere
        a, b = rng.choice(names), rng.choice(names)
        k = rng.randrange(2, 9)
        return rng.choice([f'(({a}*{a}+{b}*{b})%{k}!={rng.randrange(k)})', f'({a}*{a}+{b}*{b}>={rng.randrange(1,3)}*{a}*{b})',
                           f'({a}*{a}-{k}*{b}*{b}!={rng.randrange(-4,5)})', f'(({a}**3-{a})%{k}==0)', f'({a}<={b})',
                           f'(({a}+{b})**2>={rng.randrange(1,5)}*{a}*{b})', f'({b}==0 or {a}%{b}<9)'])
    a, b = number(rng, names, 1), number(rng, names, 1)
    return f'({a}{rng.choice(["<", "<=", ">", ">=", "==", "!="])}{b})'


def draw(rng, bounded):
    op = rng.choice(['forall', 'exists'])
    names = NAMES[:rng.choice([1, 2, 2, 3] if bounded else [1, 2, 2])]
    ends = []
    for i, v in enumerate(names):
        low = str(rng.randrange(-5, 3))
        high = str(int(low)+rng.randrange(-1 if rng.random() < .1 else 1, 9))
        if i and rng.random() < .4:
            u = names[i-1]
            low, high = rng.choice([(low, u), (u, high), (low, f'{u}+2'), (f'-{u}', f'2*{u}')])
        if not bounded and (rng.random() < .7 or i == 0):
            low, high = rng.choice([(low, None), (None, high), (None, None)])
        ends.append((v, low, high))
    p = predicate(rng, names, 2)
    term = p
    for v, low, high in reversed(ends):
        term = f'{op}({v},integers({low},{high}),{term})'
    return mission(term), op, ends, p


HOST = dict(if_=lambda c, a, b: a if c else b, abs=abs)


def enumerate_claim(op, ends, p, window):
    """Search every point in the window. Return the first decisive point and whether any point was undefined."""
    code = compile(p, 'p', 'eval')
    undefined = False
    neutral = op == 'forall'

    def go(i, env):
        nonlocal undefined
        if i == len(ends):
            try:
                return None if eval(code, HOST, env) == neutral else dict(env)
            except ZeroDivisionError:
                undefined = True
                return None
        v, low, high = ends[i]
        a = eval(low, HOST, env) if low is not None else -window
        b = eval(high, HOST, env) if high is not None else window
        # Look close to zero first so that unbounded searches usually stop early.
        for x in sorted(range(a, b+1), key=abs):
            hit = go(i+1, {**env, v: x})
            if hit:
                return hit
        return None
    return go(0, {}), undefined


def corrupt(rng, tree, axes):
    tree = json.loads(json.dumps(tree))
    for _ in range(rng.randrange(1, 4)):
        i = rng.randrange(len(tree)+1)
        new = rng.choice([0, 0, 1, ['cut', rng.randrange(-1, axes+1), rng.randrange(-1, 9)],
                          ['stride', rng.randrange(-1, axes+1), rng.randrange(0, 8)],
                          ['order', rng.randrange(-1, axes+1), rng.randrange(-1, axes+1)]])
        action = rng.randrange(3)
        if action == 0:
            tree.insert(i, new)
        elif i < len(tree):
            tree[i:i+1] = [new] if action == 1 else []
    return tree


class Soundness(unittest.TestCase):
    ROUNDS = 1

    def compare(self, value, op, hit, undefined, detail):
        neutral = op == 'forall'
        self.assertIs(type(value), bool, detail)
        if value is neutral:
            # The claim covers every point, so none may refute it or lack a value.
            self.assertIsNone(hit, detail)
            self.assertFalse(undefined, detail)
        else:
            self.assertIsNotNone(hit, detail)

    def attack(self, seed, rounds, bounded, window):
        rng = random.Random(seed)
        seen = dict(proved=0, decided=0, damaged=0, survived=0)
        for _ in range(rounds):
            m, op, ends, p = draw(rng, bounded)
            hit, undefined = enumerate_claim(op, ends, p, window[len(ends)])
            r = find(m)
            if r and r[0] is not (op == 'forall') and not hit:
                hit, _ = enumerate_claim(op, ends, p, 700)      # the deciding point can lie further out
            trees = [[0], [0, 0], [['stride', 0, 2], 0, 0]]
            if len(ends) > 1:
                i, j = rng.sample(range(len(ends)), 2)
                part = rng.choice([[0], [['order', j, i], 0, 0], [['cut', i, 1], 0, 0], [['cut', j, 2], 0, 0],
                                   [['stride', i, 2], 0, 0]])
                trees += [[['order', i, j], *part, *part], [['order', i, j], *part, 0], [['order', i, j], 1, *part]]*2
            if r:
                value = CERT.prove(m, cert(*r[1]))
                self.assertEqual(value, r[0], m)
                self.compare(value, op, hit, undefined, m)
                seen['proved' if value is (op == 'forall') else 'decided'] += 1
                trees += [corrupt(rng, r[1], len(ends)) for _ in range(4)]
            for tree in trees:
                seen['damaged'] += 1
                try:
                    value = CERT.prove(m, cert(*tree))
                except CERT.Rejected:
                    continue
                seen['survived'] += 1
                self.compare(value, op, hit, undefined, (m, tree))
        return seen

    def test_finite_boxes_against_enumeration(self):
        seen = self.attack(31415, 900*self.ROUNDS, True, {1: 0, 2: 0, 3: 0})
        self.assertGreater(seen['proved'], 100)
        self.assertGreater(seen['decided'], 200)
        self.assertGreater(seen['survived'], 100)

    def test_unbounded_claims_against_a_window(self):
        seen = self.attack(27182, 900*self.ROUNDS, False, {1: 500, 2: 60})
        self.assertGreater(seen['proved'], 40)
        self.assertGreater(seen['decided'], 200)
        self.assertGreater(seen['survived'], 100)

    def test_agrees_with_the_original_evaluator(self):
        rng = random.Random(5)
        same = 0
        while same < 25:
            m, *_ = draw(rng, True)
            r = find(m)
            if not r:
                continue
            e = evaluate(to_v114(m), {}, 10**6)
            if e['status'] == 'done':
                self.assertEqual(e['value'], CERT.prove(m, cert(*r[1])), m)
                same += 1

    def test_hand_written_proofs(self):
        for term, tree, value in [
                (f'forall(n,{N},(n**3-n)%6==0)', [['stride', 0, 6], *[0]*6], True),
                (f'forall(a,{Z},forall(b,{Z},(a+b)**2>=4*a*b))', [0]*4, True),
                (f'forall(a,{N},forall(b,integers(1,a),a*a>=b*b))', [0], True),
                (f'exists(x,{Z},exists(y,{Z},x*x-3*y*y==2))', [['stride', 0, 3], 0, 0, 0]*4, False),
                (f'forall(n,{N},n<9)', [['cut', 0, 8], 1, 0], False),
                (f'forall(a,{N},forall(b,{N},a**4+b**4>=a**3*b+a*b**3))', [['order', 0, 1], 0, 0], True),
                ('forall(a,integers(1,50),forall(b,integers(1,90),a**4+b**4>=a**3*b+a*b**3))', [['order', 0, 1], 0, 0], True),
                ('forall(a,integers(3,1),forall(b,integers(a,None),b<0))', [], True)]:
            self.assertIs(CERT.prove(mission(term), cert(*tree)), value, term)

    def test_false_or_unfinished_proofs(self):
        for term, tree in [
                (f'forall(n,{N},n<9)', [['cut', 0, 8], 0, 1]),              # the open cell holds the counterexample
                (f'forall(n,{N},n<9)', [['cut', 0, 8], 0]),
                # After an ordering these cells reach a = 6 and b = 7, beyond the true end at 3.
                ('exists(a,integers(0,3),exists(b,integers(0,9),a>=6))',
                 [['order', 0, 1], ['cut', 0, 3], 1, ['cut', 1, 3], 1, 0]),
                ('exists(a,integers(0,9),exists(b,integers(0,3),b>=7))',
                 [['order', 0, 1], 1, ['cut', 0, 3], 1, ['cut', 1, 3], 1, 0]),
                (f'forall(a,{N},forall(b,{N},a>=b))', [['order', 0, 1], 0]),
                (f'forall(a,{N},a>0)', [['order', 0, 0], 0, 0]), (f'forall(a,{N},a>0)', [['order', 0, 1], 0, 0]),
                (f'forall(n,{N},n>0)', [['cut', 0, 8], 0, 0, 0]),
                (f'forall(n,{Z},n*n>=0)', [0]),                             # negative half missing
                (f'forall(a,{Z},forall(b,{Z},(a+b)**2>=5*a*b))', [0]*4),
                (f'exists(a,{N},exists(b,integers(a,a-1),a==a))', [1]),
                (f'exists(a,integers(-3,None),exists(b,integers(1,a),True))', [0]),     # empty for small a
                (f'forall(a,{Z},forall(b,{Z},b==0 or a%b<=a*a+b*b))', [0]*4),           # divisor sign unknown
                (f'forall(a,{Z},a*a>=0 or 1%0==1)', [1, 1]),
                (f'forall(a,{Z},1%0==1 or a*a>=0)', [0, 0]),
                (f'forall(a,{N},a>5 and 1)', [0]), (f'forall(a,{N},exists(b,{N},b>a))', [0]),
                (f'forall(a,{N},forall(a,{N},a>0))', [0]), (f'forall(a,integers(b,None),forall(b,{N},True))', [0]),
                (f'forall(a,{N},0<a<=a)', [0]), (f'forall(a,{N},2**a>0)', [0]), (f'forall(a,{N},a>0)', [False]),
                (f'forall(a,{N},a>0)', [['cut', 0, 0], 0, 0]), (f'forall(a,{N},a>0)', [['cut', 1, 3], 0, 0]),
                (f'forall(a,{N},a>0)', [['cut', True, 3], 0, 0]), (f'forall(a,{N},a/2>0)', [0]),
                (f'count(a,{N},a>0)', [0]),
                (f'forall(a,{Z},if_(a>5,1%(a-20),0)==0 or a*a>=0)', [0, 0]),            # undefined on an open branch
                (f'forall(a,{Z},(a%7+1%(a-20))==0 or a*a>=0)', [0, 0]),
                ('forall(a,integers(0,10),500-a**3>=0)', [0]),                          # needs the full power
                ('forall(a,integers(0,10),forall(b,integers(0,10),900-a*b*b>=0))', [0])]:
            with self.assertRaises(CERT.Rejected, msg=(term, tree)):
                CERT.prove(mission(term), cert(*tree))

    def test_quadratic_elimination(self):
        rng = random.Random(8)
        yes = no = 0
        for _ in range(1500):
            p = {}
            for e in ((0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)):
                p[e] = rng.randrange(-3, 7)
            p = {e: c for e, c in p.items() if c}
            values = [sum(c*x**e[0]*y**e[1] for e, c in p.items()) for x in range(-12, 13) for y in range(-12, 13)]
            if box.semidefinite(p, 2):
                yes += 1
                self.assertGreaterEqual(min(values), 0, p)
            no += min(values) < 0
        self.assertGreater(yes, 50)
        self.assertGreater(no, 500)


class Solving(unittest.TestCase):
    def setUp(self):
        d = TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.path = Path(d.name)/'m.json'

    def solve(self, term, **k):
        self.path.write_text(json.dumps(mission(term)))
        return solve.run(self.path, 1000000, **k)

    def test_claims_without_a_reference(self):
        for term, value in [(f'forall(n,{N},(n**3-n)%6==0)', True), (f'forall(n,{N},n*n+n+41!=1681)', False),
                            (f'forall(a,{Z},forall(b,{Z},(a*a+b*b)%4!=3))', True),
                            (f'exists(x,{Z},exists(y,{Z},x*x-7*y*y==3))', False),
                            (f'forall(n,integers(1000,None),n**3>900*n*n+90000*n)', True)]:
            r = self.solve(term)
            self.assertEqual((r['status'], r.get('answer'), r.get('evidence_kind'), r.get('solved_by')),
                             ('solved', value, 'certified', 'claims'), term)
            self.assertNotIn('"tree"', json.dumps(r))
            self.assertEqual(r['paid'], sum(r['ledger'].values()))

    def test_persistent_worker_and_controls(self):
        self.path.write_text(json.dumps(mission(f'forall(n,{N},(n**3-n)%6==0)')))
        with worker.Session(self.path.with_suffix('.db')) as s:
            r = s.process(self.path, 100000, mode='hub')
        self.assertEqual((r['status'], r['route'], r['evidence']), ('solved', 'claims', 'certified'))
        r = solve.run(self.path, 20000, use_hub=False, reference=True)
        self.assertNotIn('claims', [x['name'] for x in r['routes']])

    def test_single_finite_ranges_keep_their_route(self):
        r = self.solve('forall(n,integers(1,1000000),(n**3-n)%6==0)')
        self.assertEqual((r['status'], r['solved_by']), ('solved', 'shape'))


class Policy(unittest.TestCase):
    CLAIM = f'forall(a,{N},forall(b,{N},a**4+b**4>=a**3*b+a*b**3))'
    LATER = f'forall(a,{N},forall(b,{N},3*(a**4+b**4)+5>=3*(a**3*b+a*b**3)))'

    def test_learned_order_persists_and_only_changes_order(self):
        with TemporaryDirectory() as d:
            path = Path(d)/'m.json'

            def job(term, mode, research=0, db='a.db'):
                path.write_text(json.dumps(mission(term)))
                with worker.Session(Path(d)/db) as s:
                    r = s.process(path, 400000, mode=mode, research=research, details=True)
                    self.assertEqual(r['paid'], r['solve']+r['research']['work'])
                    return r, s.status(), next(x['evidence'] for x in r['report']['routes'] if x['name'] == 'claims')
            r, st, ev = job(self.CLAIM, 'hub', 200000)
            self.assertEqual(r['status'], 'solved')
            self.assertEqual(sum(r['research']['claims']['ledger'].values()), r['research']['claims']['work'])
            self.assertEqual(set(st['inventory']['claims']['first_move'].values()), {'order'})
            self.assertIn(ev['chosen_by'], ('deep', 'lookahead'))     # the greedy order failed
            warm, after, ev = job(self.LATER, 'hub-frozen')
            self.assertIn(ev['chosen_by'], ('policy', 'deep'))     # an invented move may now come first
            self.assertEqual(after['digest'], st['digest'])
            cold, _, ev = job(self.LATER, 'hub-frozen', db='b.db')
            self.assertEqual((warm['answer'], warm['evidence']), (cold['answer'], cold['evidence']))
            self.assertLess(warm['solve'], cold['solve'])

    def test_study_respects_its_budget(self):
        for cap in (1, 10, 200, 3000, 40000):
            d = claim_policy.initial()
            r = claim_policy.study(d, mission(self.CLAIM), cap)
            self.assertLessEqual(r['work'], cap)
            self.assertEqual(r['work'], sum(r['ledger'].values()))
            claim_policy.validate(d)
        for term in (f'forall(n,{N},exists(m,{N},m>n))', f'forall(n,{N},2**n>n)', f'forall(n,{N},n<5)', 'forall(n,integers(3,1),n>5)'):
            d = claim_policy.initial()
            claim_policy.study(d, mission(term), 20000)
            self.assertEqual(d['table'], {}, term)

    def test_invalid_records_and_bounded_store(self):
        d = claim_policy.initial()
        for i in range(400):
            claim_policy.note(d, (f'3|sign|2|{i},1|0|0000', '2|sign|2|4|11', '1|sign|2|1', '0|sign'), 'order', 1+i % 9)
        claim_policy.validate(d)
        self.assertLessEqual(len(d['table']), claim_policy.LIMIT)
        self.assertIn('0|sign', d['table'])
        for key, row in [('0|sign', dict(serial=1, moves=dict(order=[1, 0.5]))), ('0|sign', dict(serial=1, moves=dict(evil=[1, 1]))),
                         ('0|other', dict(serial=1, moves={})), ('0|sign', dict(serial=9, moves={})), ('x', {})]:
            with self.assertRaises(ValueError):
                claim_policy.validate(dict(version=1, serial=1, jobs=1, table={key: row}))

    def test_any_order_of_moves_is_safe(self):
        rng = random.Random(12)
        for _ in range(150):
            m, op, ends, p = draw(rng, True)
            hit, undefined = enumerate_claim(op, ends, p, 0)

            def policy(q, sizes, meter):
                moves = list(claims.CHOICES[q.kind])
                rng.shuffle(moves)
                return moves
            try:
                value, tree = claims.search(statement(Arena(Meter(10**6)), m), Meter(60000), {}, policy)
            except (Exhausted, TypeError, *UNSUPPORTED):
                continue
            self.assertIs(CERT.prove(m, cert(*tree)), value, m)
            self.assertEqual(hit is None, value is (op == 'forall'), m)


if __name__ == '__main__':
    unittest.main()


class Strategies(unittest.TestCase):
    def test_variants_keep_or_change_truth_but_stay_well_formed(self):
        import claim_strategy as S
        rng = random.Random(3)
        base = [mission(f'forall(a,{N},forall(b,integers(1,a),a*a>=b*b))'), mission(f'forall(n,{Z},(n**3-n)%6==0)'),
                mission(f'exists(x,{Z},exists(y,{Z},x*x-7*y*y==3))'), mission('forall(a,integers(0,5),a<9)')]
        made = 0
        for _ in range(300):
            m = rng.choice(base)
            v = S.variant(rng, m)
            if v is None:
                continue
            made += 1
            to_v114(v)
            if '+p' in v['term'].replace(' ', '') and 'integers(0,None)' in v['term']:
                # v -> v + p with p >= 0 on an unbounded range keeps the verdict.
                r = find(v, 200000)
                if r:
                    self.assertIs(r[0], find(m)[0], v)
        self.assertGreater(made, 100)

    def test_any_strategy_is_safe_and_strategies_validate(self):
        import claim_strategy as S
        rng = random.Random(4)
        for _ in range(80):
            s = []
            for _ in range(rng.randrange(1, 5)):
                s = S.mutate(rng, s, None, False)
            S.validate(s)
            m, op, ends, p = draw(rng, True)
            hit, _ = enumerate_claim(op, ends, p, 0)
            try:
                value, tree = claims.search(statement(Arena(Meter(10**6)), m), Meter(60000), {},
                                            claim_policy.reader(claim_policy.initial(), strategy=s))
            except (Exhausted, TypeError, *UNSUPPORTED):
                continue
            self.assertIs(CERT.prove(m, cert(*tree)), value)
            self.assertEqual(hit is None, value is (op == 'forall'))
        for bad in ([['sign', [], []]], [['sign', [['vars', '=', 9]], ['shift']]], [['nope', [], ['shift']]],
                    [['sign', [], ['residue']]], [['sign', [], ['shift', 'shift']]], [['sign', [], ['shift']]]*9):
            with self.assertRaises((ValueError, TypeError)):
                S.validate(bad)

    def test_guard_keeps_every_finished_claim_and_drops_untested_rules(self):
        import claim_strategy as S
        pool = [mission(f'forall(a,{N},forall(b,{N},a**4+b**4>=a**3*b+a*b**3))'), mission(f'forall(n,{Z},(n**3-n)%6==0)'),
                mission(f'exists(x,{Z},exists(y,{Z},x*x-7*y*y==3))'), mission(f'forall(n,integers(5,None),n*n>4*n+4)')]
        table = claim_policy.initial()
        d = dict(S.initial(), pool=pool)
        S.evolve(d, table, 4_000_000, guard=True, salt=0)
        starts = [S.prepared(x, Meter(10**6)) for x in pool+d['practice']]
        first = None
        for entry in d['lineage']:
            hits = __import__('collections').Counter()
            got = S.score(entry['strategy'], table, starts, Meter(10**8), hits=hits)
            self.assertTrue(all(hits[i] for i in range(len(entry['strategy']))), entry)
            if first is not None:
                self.assertTrue(set(first) <= set(got[3]))
            first = got[3]

    def test_majority_vote_and_fallback(self):
        import claim_strategy as S
        q = claims.Question('sign', {(4, 0): 1, (0, 4): 1, (3, 1): -1, (1, 3): -1})
        sizes = [None, None]
        state = claim_policy.initial()
        rule = lambda move: [['sign', [['vars', '=', 2]], [move]]]                    # noqa: E731
        for crew, first in [(['order', 'order', 'peel'], 'order'), (['order', 'peel', 'bisect'], None),
                            (['order', None, None], None)]:
            state['evolved'] = dict(S.initial(), members=[dict(S.member(), strategy=rule(x) if x else [])
                                                          for x in crew])
            S.check(state['evolved'])
            got = claim_policy.reader(state)(q, sizes, Meter(10**6))[0]
            self.assertEqual(got, first or claims.CHOICES['sign'][0], crew)
        # A useless first stage costs a bounded share, then the fallback order still proves the claim.
        m = mission(f'forall(n,{N},(n**3-n)%6==0)')
        task = statement(Arena(Meter(10**6)), m)
        ev = {}
        value, tree = claims.search(task, Meter(60000), ev, lambda q, s, meter: ('bisect',),
                                    fallback=claims.default)
        self.assertEqual((value, ev['chosen_by']), (True, 'fallback'))
        self.assertIs(CERT.prove(m, cert(*tree)), True)

    def test_generators_and_their_search(self):
        import claim_strategy as S
        rng = random.Random(9)
        pool = [mission(f'forall(a,{N},forall(b,integers(1,a),a*a>=b*b))'), mission(f'forall(n,{Z},(n**3-n)%6==0)'),
                mission(f'exists(x,{Z},exists(y,{Z},x*x-7*y*y==3))'), mission(f'forall(a,{Z},forall(b,{Z},(a+b)**2>=4*a*b))')]
        seen = set()
        for _ in range(400):
            g = S.mutate_generator(rng, S.REFERENCE)
            v = S.generated(rng, rng.choice(pool), g)
            if v:
                to_v114(v)
                seen.add(v['term'])
        self.assertGreater(len(seen), 100)
        for kind in S.TRANSFORMS:
            self.assertTrue(any(S.transform(random.Random(k), x, kind) for k in range(20) for x in pool), kind)
        for bad in (dict(S.GENERATOR, depth=4), dict(S.GENERATOR, weights={k: 0 for k in S.TRANSFORMS}),
                    dict(S.GENERATOR, count=7), dict(S.GENERATOR, extra=1)):
            with self.assertRaises(ValueError):
                S.check_generator(bad)
        d = dict(S.initial(), pool=pool)
        for cap in (1, 5000, 3_000_000):
            r = S.study(d, claim_policy.initial(), cap, meta=cap//2)
            self.assertLessEqual(r['work'], cap)
            self.assertEqual(r['work'], sum(r['ledger'].values()))
            S.check(d)

    def test_study_through_the_worker(self):
        import claim_strategy as S
        with TemporaryDirectory() as d:
            path, db = Path(d)/'m.json', Path(d)/'s.db'
            for term in (f'forall(a,{N},forall(b,{N},a**4+b**4>=a**3*b+a*b**3))', f'forall(n,{Z},(n**3-n)%6==0)'):
                path.write_text(json.dumps(mission(term)))
                with worker.Session(db) as s:
                    s.process(path, 200000, mode='hub', research=0)
            with worker.Session(db) as s, s.db:
                revision, live, digest = s.read()
                self.assertEqual(len(live['claims']['evolved']['pool']), 2)
                r = S.study(live['claims']['evolved'], live['claims'], 3_000_000)
                self.assertLessEqual(r['work'], 3_000_000)
                s.save_live(revision, live, digest)
            with worker.Session(db) as s:
                state = s.read()[1]['claims']
                S.check(state['evolved'])
                self.assertGreater(sum(x['tried'] for x in state['evolved']['members']), 0)
                self.assertIn('children_tried', s.status()['inventory']['claims'])
                self.assertEqual(len(state['evolved']['members']), S.MEMBERS)
            path.write_text(json.dumps(mission(f'forall(n,{N},(n**5-n)%30==0)')))
            with worker.Session(db) as s:
                r = s.process(path, 200000, mode='hub-frozen', details=True)
            self.assertEqual((r['status'], r['evidence']), ('solved', 'certified'))
            for cap in (1, 50, 5000, 300000):
                e = json.loads(json.dumps(state['evolved']))
                e['fitness'], e['practice'] = None, []
                r = S.evolve(e, state, cap)
                self.assertLessEqual(r['work'], cap)
                self.assertEqual(r['work'], sum(r['ledger'].values()))
                S.check(e)


class Deep(unittest.TestCase):
    SCHUR = f'forall(a,{O},forall(b,{O},forall(c,{O},a*(a-b)*(a-c)+b*(b-a)*(b-c)+c*(c-a)*(c-b)>=0)))'

    def run_search(self, term, cap, deep):
        m, ev = Meter(cap), {}
        value, tree = claims.search(statement(Arena(Meter(10**6)), mission(term)), m, ev, claims.default, deep=deep)
        self.assertIs(CERT.prove(mission(term), cert(*tree)), value)
        return value, ev, m.paid

    def test_deep_search_proves_what_greedy_misses_and_templates_cut_the_cost(self):
        import claim_deep as D
        with self.assertRaises((Exhausted, *UNSUPPORTED)):
            self.run_search(self.SCHUR, 200000, None)
        value, ev, cold = self.run_search(self.SCHUR, 200000, D.settings())
        self.assertEqual((value, ev['chosen_by']), (True, 'deep'))
        library = D.Library()
        self.run_search(self.SCHUR, 200000, D.settings(library, True, keep=True))
        self.assertEqual(len(library.entries), 1)
        later = f'forall(a,{N},forall(b,{N},forall(c,{N},3*(a*(a-b)*(a-c)+b*(b-a)*(b-c)+c*(c-a)*(c-b))+2>=0)))'
        value, ev, warm = self.run_search(later, 200000, D.settings(library, True, keep=True))
        self.assertEqual((value, ev['chosen_by']), (True, 'deep'))
        self.assertLess(warm, cold)

    def test_any_library_is_safe(self):
        import claim_deep as D
        rng = random.Random(21)
        library = D.Library(scramble=random.Random(1))
        for _ in range(40):
            library.entries.append(dict(keys=('x', 'x', 'x', f'0|{rng.choice(["sign", "mod", "equation"])}'),
                                        template=library.scrambled([['order', 0, 1], [[['cut', 0, 1], [None, None]],
                                                                                      None]]), wins=1, used=0))
        checked = 0
        for _ in range(250):
            m, op, ends, p = draw(rng, rng.random() < .5)
            hit, undefined = enumerate_claim(op, ends, p, 0 if all(x[2] is not None for x in ends) else 60)
            for deep in (D.settings(), D.settings(library, True, keep=True)):
                try:
                    value, tree = claims.search(statement(Arena(Meter(10**6)), m), Meter(60000), {}, claims.default,
                                                deep=deep)
                except (Exhausted, TypeError, *UNSUPPORTED):
                    continue
                self.assertIs(CERT.prove(m, cert(*tree)), value, m)
                if value is (op == 'forall'):
                    self.assertIsNone(hit, m)
                checked += 1
        self.assertGreater(checked, 150)

    def test_templates_round_trip_and_scramble_keeps_shape(self):
        import claim_deep as D
        axes = [0, 2, 3]
        for action in (['order', 2, 0], ['cut', 3, 1], ['stride', 0, 2]):
            self.assertEqual(D.from_roles(D.to_roles(action, axes), axes), action)
        self.assertIsNone(D.from_roles(['order', 0, 3], axes))
        t = [['order', 0, 1], [[['order', 1, 2], [None, None]], None]]
        s = D.Library(scramble=random.Random(3)).scrambled(t)
        self.assertEqual((len(s[1]), s[1][1], len(s[1][0][1])), (2, None, 2))
        for action, sizes, ok in ((['cut', 0, 1], [1, None], False), (['stride', 1, 2], [None, 1], False),
                                  (['order', 0, 1], [None, 5], True), (['order', 0, 0], [None, None], False)):
            self.assertIs(D.valid(action, sizes), ok)


class InventedMoves(unittest.TestCase):
    def test_hub_keeps_invented_moves_and_frozen_mode_does_not(self):
        import claim_deep as D
        first = f'forall(a,{O},forall(b,{O},forall(c,{O},a*(a-b)*(a-c)+b*(b-a)*(b-c)+c*(c-a)*(c-b)>=0)))'
        later = f'forall(a,{N},forall(b,{N},forall(c,{N},2*(a*(a-b)*(a-c)+b*(b-a)*(b-c)+c*(c-a)*(c-b))+1>=0)))'
        with TemporaryDirectory() as d:
            path, db = Path(d)/'m.json', Path(d)/'s.db'

            def job(term, mode):
                path.write_text(json.dumps(mission(term)))
                with worker.Session(db) as s:
                    r = s.process(path, 1_000_000, mode=mode, research=0, details=True)
                    return r, s.read()[1].get('claims', {}).get('library', []), s.status()
            r, library, _ = job(later, 'hub-frozen')
            self.assertEqual(library, [])
            r, library, status = job(first, 'hub')
            self.assertEqual((r['status'], r['evidence']), ('solved', 'certified'))
            self.assertEqual(len(library), 1)
            self.assertEqual(status['inventory']['claims']['invented_moves'], 1)
            D.check(library)
            r, again, _ = job(later, 'hub-frozen')
            self.assertEqual((r['status'], again), ('solved', library))
            ev = next(x['evidence'] for x in r['report']['routes'] if x['name'] == 'claims')
            self.assertEqual(ev['chosen_by'], 'deep')
        for bad in ([dict(keys=['a']*4, template=[['jump', 0, 1], []], wins=1, used=0)],
                    [dict(keys=['a']*3, template=None, wins=1, used=0)],
                    [dict(keys=['a']*4, template=None, wins=-1, used=0)], 'x'):
            with self.assertRaises(ValueError):
                D.check(bad)


class ScrambledControl(unittest.TestCase):
    def test_scrambled_library_never_stores_the_true_template(self):
        import claim_deep as D
        t = [['order', 0, 1], [[['order', 1, 2], [None, None]], [['order', 0, 2], [None, None]]]]
        plain, mixed = D.Library(), D.Library(scramble=random.Random(1))
        for lib in (plain, mixed):
            lib.store(['a', 'b', 'c', 'd'], t)
        self.assertEqual(plain.entries[0]['template'], t)
        self.assertNotEqual(mixed.entries[0]['template'], t)


class Composition(unittest.TestCase):
    def test_moves_built_from_moves_prove_a_four_variable_claim(self):
        import claim_deep as D
        teach = [f'forall(a,{O},forall(b,{O},forall(c,{O},a*(a-b)*(a-c)+b*(b-a)*(b-c)+c*(c-a)*(c-b)>=0)))',
                 f'forall(a,{O},forall(b,{O},forall(c,{O},a**4+b**4+c**4>=a*a*b*b+b*b*c*c+c*c*a*a)))']
        goal = f'forall(a,{O},forall(b,{O},forall(c,{O},forall(d,{O},a**4+b**4+c**4+d**4>=4*a*b*c*d))))'
        found = {}
        for compose in (False, True):
            library = D.Library()
            for term in teach:
                claims.search(statement(Arena(Meter(10**6)), mission(term)), Meter(400000), {}, claims.default,
                              deep=D.settings(library, True, keep=True, compose=compose))
            before = len(library.entries)
            m, ev = Meter(5_000_000), {}
            try:
                value, tree = claims.search(statement(Arena(Meter(10**6)), mission(goal)), m, ev, claims.default,
                                            deep=D.settings(library, True, keep=True, compose=compose))
                self.assertIs(CERT.prove(mission(goal), cert(*tree)), True)
                found[compose] = (len(library.entries) > before, max(D.check_template(e['template'])
                                                                     for e in library.entries))
            except (Exhausted, *UNSUPPORTED):
                found[compose] = None
        self.assertIsNone(found[False])
        self.assertTrue(found[True][0])
        self.assertGreater(found[True][1], 5)          # the new move is larger than the ones it was built from

    def test_any_composition_is_safe(self):
        import claim_deep as D
        rng = random.Random(33)
        library = D.Library(scramble=random.Random(2))
        for _ in range(12):
            library.store([f'3|x{rng.random()}', 'y', 'z', f'0|{rng.choice(["sign", "mod", "equation"])}'],
                          [['order', 0, 1], [[['order', 1, 2], [None, None]], [['cut', 0, 1], [None, None]]]])
        checked = 0
        for _ in range(250):
            m, op, ends, p = draw(rng, rng.random() < .5)
            hit, undefined = enumerate_claim(op, ends, p, 0 if all(x[2] is not None for x in ends) else 60)
            for deep in (D.settings(compose=True), D.settings(library, True, keep=True, compose=True)):
                try:
                    value, tree = claims.search(statement(Arena(Meter(10**6)), m), Meter(60000), {}, claims.default,
                                                deep=deep)
                except (Exhausted, TypeError, *UNSUPPORTED):
                    continue
                self.assertIs(CERT.prove(m, cert(*tree)), value, m)
                if value is (op == 'forall'):
                    self.assertIsNone(hit, m)
                else:
                    self.assertIsNotNone(hit if hit else enumerate_claim(op, ends, p, 700)[0], m)
                checked += 1
        self.assertGreater(checked, 150)


class DeepMoves(unittest.TestCase):
    def test_deep_and_large_moves_are_valid(self):
        import claim_deep as D
        t = None
        for _ in range(40):
            t = [['order', 0, 1], [t, None]]
        D.check([dict(keys=['a']*4, template=t, wins=1, used=0)])
        self.assertEqual(D.size(t), 40)
