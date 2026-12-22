"""The registry of supplied pieces, and the switches that remove them for ablation."""
import ast
from pathlib import Path
import unittest

import questions_worker as worker  # noqa: F401  (puts engine/ on the path)
import claim_deep
import claims
import supplied
from boundary import certificate as CERT
from inquiry.spaces import UNSUPPORTED, statement
from psolve.base_objects import Arena
from psolve.universal_discovery import Exhausted, Meter
from tests.test_certificate import mission

ROOT = Path(__file__).resolve().parents[1]
CLAIMS = [
    ('forall(a,integers(0,None),forall(b,integers(0,None),a**4+b**4>=a**3*b+a*b**3))', True),
    ('forall(n,integers(None,None),(n**3-n)%6==0)', True),
    ('exists(x,integers(None,None),exists(y,integers(None,None),3*x*x-5*y*y==2))', False),
    ('forall(a,integers(1,None),forall(b,integers(1,a),a**3>=b**3))', True),
    ('forall(a,integers(0,None),forall(b,integers(0,None),forall(c,integers(0,None),'
     '(a+b)*(b+c)*(c+a)>=8*a*b*c)))', True),
    ('forall(a,integers(0,None),forall(b,integers(0,None),a**3+b**3+5>=6*a*b))', False),
]


def run(term, cap=300000, deep=True):
    m, ev = Meter(cap), {}
    tree = claims.search(statement(Arena(m), mission(term)), m, ev, claims.default,
                         deep=claim_deep.settings(None) if deep else None)[1]
    return CERT.prove(mission(term), dict(kind=claims.KIND, tree=tree)), tree, m.paid


class Registry(unittest.TestCase):
    def test_records_are_b_objects(self):
        records = supplied.records()
        self.assertEqual(len(records), len(supplied.ITEMS))
        self.assertTrue(all(r.kind == 'record' for r in records))
        names = [x['name'] for x in supplied.ITEMS]
        self.assertEqual(len(names), len(set(names)))

    def test_only_search_pieces_switch_off(self):
        for x in supplied.ITEMS:
            self.assertEqual(bool(x['switch']), x['layer'] == 'search', x['name'])

    def test_every_switch_is_read_somewhere(self):
        """A misspelt switch would silently remove nothing."""
        text = '\n'.join((ROOT/p).read_text() for p in ('engine/claims.py', 'engine/claim_deep.py',
                                                      'engine/claim_policy.py'))
        strings = {n.value for n in ast.walk(ast.parse(text)) if isinstance(n, ast.Constant) and type(n.value) is str}
        for name in supplied.ABLATABLE:
            for switch in supplied.switches(name):
                self.assertTrue(switch in claims.MOVES or switch in strings, switch)


class Switches(unittest.TestCase):
    def tearDown(self):
        claims.OFF.clear()

    def test_nothing_off_changes_nothing(self):
        claims.OFF.clear()
        before = [run(t) for t, _ in CLAIMS]
        claims.OFF.clear()
        self.assertEqual(before, [run(t) for t, _ in CLAIMS])

    def test_removing_a_piece_never_breaks_soundness(self):
        """Without any one piece the engine may fail, but a verdict it reaches still passes the boundary."""
        for name in supplied.ABLATABLE:
            claims.OFF.clear()
            claims.OFF.update(supplied.switches(name))
            for term, expected in CLAIMS:
                try:
                    value = run(term, 150000)[0]
                except (Exhausted, TypeError, *UNSUPPORTED):
                    continue
                self.assertIs(value, expected, (name, term))

    def test_switches_bite(self):
        claims.OFF.update({'decisive'})
        term = CLAIMS[5][0]
        ev, m = {}, Meter(300000)
        claims.search(statement(Arena(m), mission(term)), m, ev)
        self.assertNotIn('decided_by', ev)
        claims.OFF.clear()
        claims.OFF.update({'lookahead', 'deep search'})
        claims.OFF.update(claims.MOVES)
        with self.assertRaises((Exhausted, TypeError, *UNSUPPORTED)):
            run(CLAIMS[0][0], deep=True)

    def test_usage_is_counted(self):
        claims.FIRED.clear()
        run(CLAIMS[0][0])
        self.assertTrue(claims.FIRED)


class Menu(unittest.TestCase):
    def tearDown(self):
        claims.OFF.clear()

    def check(self, task, cert):
        try:
            return CERT.prove(task, cert)
        except CERT.Rejected:
            return None

    def test_pruning_never_loses_a_practice_claim(self):
        import claim_menu
        terms = [t for t, _ in CLAIMS[:4]]
        menu = claim_menu.prune(terms, 150000, self.check, candidates=['primitive cut', 'termwise', 'peel'])
        full = claim_menu.trial(terms, [], 150000, self.check)
        self.assertNotIn('termwise', menu['removed'])
        self.assertGreaterEqual(menu['solved'], len(full['solved']))
        self.assertEqual(len(menu['log']), 4)
        self.assertGreaterEqual(menu['setup'], full['work'])
        self.assertFalse(claims.OFF)

    def test_reader_ignores_bad_menus(self):
        import claim_menu
        self.assertEqual(claim_menu.reader({}), set())
        self.assertEqual(claim_menu.reader({'menu': {'removed': ['no such piece']}}), set())
        self.assertEqual(claim_menu.reader({'menu': {'removed': ['fixed moduli']}}), set(supplied.MODULI))

    def test_search_restores_switches(self):
        claims.OFF.add('peel')
        m = Meter(100000)
        claims.search(statement(Arena(m), mission(CLAIMS[1][0])), m, {}, off={'scan'})
        self.assertEqual(claims.OFF, {'peel'})


class Rebuild(unittest.TestCase):
    def tearDown(self):
        claims.OFF.clear()
        claims.SUBSTITUTE.clear()

    def test_boundary_answers_one_question(self):
        from boundary import box
        self.assertTrue(box.settles({(0, 0): 5, (1, 0): -1}, [6, None]))
        self.assertFalse(box.settles({(0, 0): 5, (1, 0): -1}, [7, None]))
        self.assertTrue(box.settles({(2, 0): 1, (1, 1): -2, (0, 2): 1}, [None, None]))
        self.assertFalse(box.settles({(1,): -1}, [None]))
        self.assertFalse(box.settles({'bad': 1}, [3]))
        self.assertFalse(box.settles({(1, 0): 1}, [0, 3]))

    def test_learning_never_keeps_a_false_yes(self):
        import claim_settle as S
        examples = [({(0, 0): 5, (1, 0): -1}, [6, None], True), ({(0, 0): 5, (1, 0): -1}, [7, None], False),
                    ({(0,): 3, (1,): -1, (2,): 1}, [None], True), ({(1,): -1}, [None], False),
                    ({(0,): 4, (1,): -4, (2,): 1}, [5], True), ({(0,): 1, (1,): -3, (2,): 1}, [5], False)]
        atoms = S.learn(examples)
        self.assertTrue(atoms)
        for p, s, yes in examples:
            if not yes:
                self.assertFalse(any(S.atom(a, p, s) for a in atoms))

    def test_the_termwise_bound_is_in_the_vocabulary(self):
        import random
        import claim_settle as S
        from psolve.universal_discovery import Meter as M
        rng = random.Random(3)
        for _ in range(300):
            n = rng.randrange(1, 4)
            sizes = [rng.choice([None, rng.randrange(1, 9)]) for _ in range(n)]
            p = {tuple(rng.randrange(3) for _ in range(n)): rng.randrange(-9, 10) for _ in range(rng.randrange(1, 6))}
            p = {e: c for e, c in p.items() if c}
            if p:
                self.assertEqual(S.atom(('negative', 'far'), p, sizes), claims.Cell(sizes, M(10**9)).plain(p))

    def test_composites_are_sound(self):
        """A composite that says yes must hold at every point of the cell (checked on a grid)."""
        import random
        from itertools import product
        import claim_settle as S
        rng = random.Random(5)
        # A composite is as sound as the atom inside it; these two atoms are sound on any cell.
        atoms = [(g, sp, 'negative', q) for g in S.GUARDS for sp in ('pair', 'sort') for q in ('far', 'corners')]
        checked = 0
        for _ in range(150):
            n = rng.choice([2, 3])
            sizes = [rng.choice([None, rng.randrange(2, 7)]) for _ in range(n)]
            p = {tuple(rng.randrange(3) for _ in range(n)): rng.randrange(-6, 7) for _ in range(rng.randrange(2, 6))}
            p = {e: c for e, c in p.items() if c}
            if not p:
                continue
            grid = product(*[range(8 if k is None else k) for k in sizes])
            low = min(S.value(p, x) for x in grid)
            for a in atoms:
                if S.composite(a, p, sizes):
                    checked += 1
                    self.assertGreaterEqual(low, 0, (a, p, sizes))
        self.assertGreater(checked, 20)

    def test_substitute_takes_the_slot(self):
        import claim_settle as S
        from boundary import box
        claims.OFF.add('termwise')
        asking = S.Asking(box.settles)
        claims.SUBSTITUTE['termwise'] = asking
        value = run(CLAIMS[0][0])[0]
        self.assertIs(value, True)
        self.assertTrue(asking.found)


class Hub(unittest.TestCase):
    def test_session_answers_and_limits_questions(self):
        from boundary.session import Session
        s = Session(mission(CLAIMS[0][0]), budget=10, max_questions=2)
        self.assertEqual(s.settles([[[0, 0], 5], [[1, 0], -1]], [6, None]), dict(status='answered', yes=True))
        self.assertEqual(s.settles([[[1], -1]], [None]), dict(status='answered', yes=False))
        self.assertEqual(s.settles([[[0], 1]], [3])['status'], 'refused')
        self.assertEqual((s.questions, s.meter.paid), (2, 0))
        s2 = Session(mission(CLAIMS[0][0]), budget=10)
        self.assertEqual(s2.settles('bad', [3])['status'], 'refused')
        self.assertEqual(s2.settles([[[0, 0], 1], [[0, 0], 2]], [3, 3])['status'], 'refused')

    def test_settle_state_round_trip(self):
        import claim_settle as S
        d = S.initial()
        rows = [S.encode({(0, 0): 5, (1, 0): -1}, [6, None], True), S.encode({(1,): -1}, [None], False)]
        S.merge(d, 'termwise', rows+rows)
        self.assertEqual(len(d['answers']['termwise']), 2)
        d['tests']['termwise'] = [['negative', 'far'], ['degree 2', 'sort', 'negative', 'middle']]
        S.check(d)
        for bad in (dict(d, learn='yes'), dict(d, tests={'termwise': [['nowhere', 'far']]}),
                    dict(d, answers={'other': []})):
            with self.assertRaises(ValueError):
                S.check(bad)
        self.assertIsNone(S.relearn(d, 'termwise'))          # too few answers yet

    def test_menu_state(self):
        import claim_menu
        m = claim_menu.initial(learn=True)
        claim_menu.check(m)
        for bad in (dict(m, removed=['no such piece']), dict(m, removed=['peel'], rejected=['peel']), dict(m, x=1)):
            with self.assertRaises(ValueError):
                claim_menu.check(bad)
        result = claim_menu.step(m, [t for t, _ in CLAIMS[:3]])
        self.assertEqual(result['tried'], supplied.ABLATABLE[0])
        self.assertIn(result['tried'], m['removed']+m['rejected'])
        self.assertFalse(claims.OFF)


class NewArgument(unittest.TestCase):
    def test_amgm_says_yes_only_when_nonnegative(self):
        import math
        import random
        from itertools import product
        from boundary import box
        rng, yes = random.Random(11), 0
        for _ in range(1500):
            n = rng.choice([1, 2, 3])
            sizes = [rng.choice([None, rng.randrange(2, 6)]) for _ in range(n)]
            p = {}
            for _ in range(rng.randrange(2, 7)):
                e = tuple(rng.randrange(0, 5) for _ in range(n))
                p[e] = p.get(e, 0)+rng.randrange(-6, 7)
            p = {e: c for e, c in p.items() if c}
            if p and box.Box(list(sizes), [box.MAX_WORK]).amgm(p):
                yes += 1
                grid = product(*[range(7 if k is None else k) for k in sizes])
                low = min(sum(c*math.prod(x**k for x, k in zip(pt, e)) for e, c in p.items()) for pt in grid)
                self.assertGreaterEqual(low, 0, (p, sizes))
        self.assertGreater(yes, 50)

    def test_amgm_examples_and_witness(self):
        from boundary import box
        self.assertTrue(box.settles({(6, 0, 0): 1, (0, 6, 0): 1, (0, 0, 6): 1, (2, 2, 2): -3}, [None]*3))
        self.assertFalse(box.settles({(6, 0, 0): 1, (0, 6, 0): 1, (0, 0, 6): 1, (2, 2, 2): -4}, [None]*3))
        why = box.explain({(4, 0): 1, (0, 4): 1, (3, 1): -1, (1, 3): -1}, [None, None])
        self.assertEqual(why[0], 'amgm')
        self.assertEqual(box.explain({(1, 0): -1}, [None, None]), None)
        self.assertIsNone(box.barycentric((1, 1), [(2, 0), (0, 3)]))
        self.assertEqual(box.barycentric((1, 1), [(2, 0), (0, 2)]), [1/2, 1/2])

    def test_patterns_are_valid_steps(self):
        import claim_settle as S
        from boundary import box
        from psolve.universal_discovery import Meter as M
        why = box.explain({(4, 0): 1, (0, 4): 1, (3, 1): -1, (1, 3): -1}, [None, None])
        pats = S.learn_patterns([why[1]])
        for rows in pats:
            self.assertIsNotNone(S.pattern((0, 0), [(d, (w.numerator, w.denominator)) for d, w in rows]))
        test = S.Patterns(pats, limits=[2, 2])
        self.assertTrue(test({(4, 0): 2, (0, 4): 2, (3, 1): -2, (1, 3): -2}, [None, None], M(10**6)))
        self.assertFalse(test({(4, 0): 1, (0, 4): 1, (3, 1): -3}, [None, None], M(10**6)))
        self.assertIsNone(S.pattern((0, 0), [((1, 0), (1, 2)), ((0, 1), (1, 2))]))

    def test_memory_and_guard_do_not_change_answers(self):
        import random
        import claim_settle as S
        from boundary import box
        from psolve.universal_discovery import Meter as M
        rng, witnesses, settled = random.Random(2), [], []
        polys = []
        for _ in range(400):
            p = {(rng.randrange(5), rng.randrange(5)): rng.randrange(-4, 5) for _ in range(rng.randrange(2, 6))}
            p = {e: c for e, c in p.items() if c}
            if p:
                polys.append(p)
                why = box.explain(p, [None, None])
                if type(why) is tuple:
                    witnesses.append(why[1])
                    settled.append(p)
        pats = S.learn_patterns(witnesses)
        plain, kept = S.Patterns(pats), S.Patterns(pats, guard=S.learn_guard(settled), remember=True)
        for p in polys+polys:
            if S.inside(kept.guard, p):
                self.assertEqual(plain(p, [None, 4], M(10**9)), kept(p, [None, 4], M(10**9)))
        for p in settled:
            self.assertTrue(S.inside(kept.guard, p))


if __name__ == '__main__':
    unittest.main()
