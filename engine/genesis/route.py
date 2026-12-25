"""The derivation route: count and total questions answered through statements about their ground-up definitions.

A mission's term (V185 text, e.g. 'total(x, integers(1, N), x % m)') is translated into definitions
(genesis/defs.py), with every parameter kept as a symbol. The route looks for a statement about the question's own
function Q that makes evaluation at the stated size cheap, then evaluates it with a metered evaluator.

Statements come from a book of shapes the engine learned between generations (learn(), below): each is a right side
with holes, such as
    Q(N, ...) = Q(mod(N, P), ...) + Q(P, ...) * quot(N, P)
where P is a hole for a term over the other parameters. Within a problem's budget the route only instantiates
shapes. For each shape it tries P over the other parameters and their pairwise products, then tests the instance by
evaluating both sides at the stated parameters for every N up to 2P + 3. It tries to prove the instance (the
induction prover with the engine's library) and, when the caller passes in the boundary's induction checker, has it
replay the proof. Evidence:
    proved       the statement was proved for all values and the checker replayed the proof
    conjecture   the statement held at every value tested; not proved
Either way the boundary judges the answer itself.

learn() is the expensive part. It searches recorded training problems for such statements (terms over the
parameters built from add, mul, quot and mod, where the question's own function at smaller arguments counts as one
leaf). It keeps a statement only if it holds at many points, and stores it as a shape: the question's function, the
bound and the term at which Q is evaluated become holes. A parameter that varies between tasks is never stored as a
literal (V2's rule: a varying literal must be explained by an input).
"""
import json
import os
import random
import time
from pathlib import Path

from . import defs as D
from . import induct as I
from . import invent as V
from . import bwire as W

HERE = Path(__file__).resolve().parent
LIBRARY = HERE/'library.bwire.json'          # lemmas the engine proved (exploration and its curriculum)
BOOK = Path(os.environ.get('PSOLVER_SHAPES', HERE/'shapes.json'))   # learned between generations; absent: none
ACCEPTS = ('term/count', 'term/total')
MAX_PERIOD = 5_000
PROOF_WORK, PROOF_SECONDS = 100_000, 8      # a proof attempt is a bounded share of the problem's budget


# ---------------------------------------------------------------- shapes
def hole(name, *args):
    return ('@'+name,)+args


def abstract_statement(rhs, term, params):
    """A right side as a shape: the question's function -> @Q, the bound -> @N, and the argument at which Q is
    evaluated (the period P, as in Q(P) and mod(N, P)) -> @P."""
    q, n = term[0], params[0]
    periods = set()

    def scan(t):
        if t[0] == q:
            a = t[1]
            if a[0] == 'mod' and a[1] == D.v(n):
                periods.add(a[2])
            elif a != D.v(n):
                periods.add(a)
        for x in t[1:] if t[0] != 'v' else ():
            scan(x)
    scan(rhs)
    if len(periods) > 1:
        return None
    p = periods.pop() if periods else None

    def go(t):
        if p is not None and t == p:
            return hole('P')
        if t == D.v(n):
            return hole('N')
        if t[0] == q:
            return hole('Q', go(t[1]))
        if t[0] == 'v':
            return t if t[1] not in params else hole('param', t[1])
        return (t[0],)+tuple(go(a) for a in t[1:])
    return go(rhs)


def instantiate(shape, term, params, period):
    q, n, rest = term[0], params[0], tuple(term[2:])

    def go(t):
        h = t[0]
        if h == '@P':
            return period
        if h == '@N':
            return D.v(n)
        if h == '@Q':
            return (q, go(t[1]))+rest
        if h == '@param':
            return None
        if h == 'v':
            return t
        kids = tuple(go(a) for a in t[1:])
        return None if any(k is None for k in kids) else (h,)+kids
    return go(shape)


def periods(params):
    others = [D.v(p) for p in params[1:]]
    out = list(others)
    for i, a in enumerate(others):
        for b in others[i+1:]:
            out.append(('mul', a, b))
    return out


def load_book(path=None):
    try:
        data = json.loads(Path(path or BOOK).read_text())
    except (OSError, ValueError):
        return []
    a = W.arena()
    return [dict(shape=W.unterm(a.unpack(s['shape'])), origin=s.get('origin', '')) for s in data['shapes']]


def save_book(shapes, path=None):
    path = path or BOOK
    a = W.arena()
    data = dict(schema='genesis-shapes/1', shapes=[dict(shape=a.pack(W.term(a, encode_holes(s['shape']))),
                                                       origin=s.get('origin', '')) for s in shapes])
    Path(path).write_text(json.dumps(data, indent=1))


def encode_holes(t):
    return t          # holes are ordinary heads ('@P', ...) and survive the wire as term/@P


# ---------------------------------------------------------------- the route
def library():
    if LIBRARY.exists():
        return W.load(LIBRARY)
    th = D.Theory()
    return th, [], [], set()


def route(ctx, cap, book=None):
    mission = ctx['mission']
    text, values = mission.get('term'), mission.get('parameters', {})
    if not isinstance(text, str) or not text.startswith(('count(', 'total(')):
        return dict(status='not_applicable', reason='not a count or total', paid=0)
    meter = D.Meter(cap)
    th0, lemmas, certs, inactive = library()
    try:
        term, th, params = D.translate(text, th0, prefix='q')
    except (ValueError, SyntaxError) as e:
        return dict(status='not_applicable', reason=f'not described from the ground up: {e}', paid=0)
    if not params or params[0] not in values or any(p not in values for p in params):
        return dict(status='not_applicable', reason='parameters missing', paid=0)
    shapes = load_book() if book is None else book
    if not shapes:
        return dict(status='no_candidate', reason='no learned shapes', paid=0)
    ev = D.make_evaluator(th, meter=meter)
    tried = []
    try:
        for s in shapes:
            for per in periods(params):
                rhs = instantiate(s['shape'], term, params, per)
                if rhs is None:
                    continue
                pv = ev(per, values)
                if not 0 < pv <= MAX_PERIOD:
                    continue
                ok = all(ev(term, dict(values, **{params[0]: k})) == ev(rhs, dict(values, **{params[0]: k}))
                         for k in range(0, 2*pv+4))
                tried.append(dict(statement=f'{D.show(term)} = {D.show(rhs)}', held=ok))
                if not ok:
                    continue
                answer = ev(rhs, values)
                kind, proof = 'conjecture', None
                left = cap-meter.paid
                checker = (ctx.get('checks') or {}).get('induction')
                if left > 10_000:
                    p = V.Inventor(th, lemmas, step_limit=20_000, max_work=min(left//4, PROOF_WORK), invent=False)
                    p.certs, p.inactive = list(certs), set(inactive)
                    p.strong = p.plain = True
                    p.deadline = time.time()+PROOF_SECONDS
                    cert = p.prove(term, rhs)
                    meter.paid += p.work
                    if cert is not None:
                        verdict = checker(th.signature(), th.definitions(), p.library(), ((term, rhs), cert)) \
                            if checker else (False, 'no checker passed in')
                        if verdict[0]:
                            kind, proof = 'proved', 'boundary/induction replayed the proof'
                        else:
                            proof = f'proof not accepted: {verdict[1]}'
                return dict(status='candidate', answer=answer, paid=min(cap, meter.paid), kind=kind,
                            evidence=dict(statement=f'{D.show(term)} = {D.show(rhs)}', shape=s.get('origin', ''),
                                          tested=f'every {params[0]} up to {2*pv+3} at the stated parameters',
                                          proof=proof, tried=tried))
    except D.Spent:
        return dict(status='no_candidate', reason='evaluation budget', paid=cap, tried=tried)
    except D.Big:
        return dict(status='no_candidate', reason='a value grew too large', paid=min(cap, meter.paid), tried=tried)
    return dict(status='no_candidate', reason='no shape held', paid=min(cap, meter.paid), tried=tried)


# ---------------------------------------------------------------- learning between generations
def search(text, max_size=9, seconds=120, log=None):
    """Statements about one recorded problem's function: right sides over its parameters, with the function itself at
    smaller arguments as leaves, that agree with it at every sample. Expensive; used only between generations."""
    th0, _, _, _ = library()
    term, th, params = D.translate(text, th0, prefix='q')
    n, others = params[0], params[1:]
    rest = tuple(term[2:])
    leaves = [(D.Z, I.NAT)]+[(D.v(p), I.NAT) for p in params]
    for per in periods(params):
        leaves.append(((term[0], per)+rest, I.NAT))
        leaves.append(((term[0], ('mod', D.v(n), per))+rest, I.NAT))
    rng = random.Random(3)
    envs = [{p: (i if j == 0 else rng.randint(1, 5)) for j, p in enumerate(params)} for i in range(0, 14)]
    envs += [{p: (rng.randint(0, 40) if j == 0 else rng.randint(1, 6)) for j, p in enumerate(params)} for _ in range(12)]
    ev = th.evaluator()
    deadline = time.time()+seconds

    def fp(t):
        out = []
        for e in envs:
            try:
                out.append(ev(t, e))
            except D.Big:
                return None
        return tuple(out)
    target = fp(term)
    seen, found = set(), []

    class Stop(Exception):
        pass

    def keep(t, k):
        if time.time() > deadline:
            raise Stop
        f = fp(t)
        if f is None or f in seen:
            return False
        seen.add(f)
        if f == target:
            found.append(t)
        return True
    try:
        I.terms_by_size({k: ((I.NAT, I.NAT), I.NAT) for k in ('add', 'mul', 'quot', 'mod')}, leaves, max_size, keep)
    except Stop:
        pass
    # a statement must also hold well beyond the samples
    more = [{p: (rng.randint(0, 150) if j == 0 else rng.randint(1, 9)) for j, p in enumerate(params)} for _ in range(60)]
    good = []
    for t in found:
        try:
            if all(ev(term, e) == ev(t, e) for e in more):
                good.append(t)
        except D.Big:
            continue
    if log:
        log(f'  {text}: {len(found)} agreed at the samples, {len(good)} beyond them')
    return term, params, good


def learn(texts, seconds=120, log=None):
    """Shapes from recorded problems, deduplicated. Each shape notes the problem it came from."""
    shapes, keys = [], set()
    for text in texts:
        try:
            term, params, good = search(text, seconds=seconds, log=log)
        except (ValueError, SyntaxError):
            continue
        for rhs in good:
            s = abstract_statement(rhs, term, params)
            if s is None or '@param' in json.dumps(s):
                continue
            k = json.dumps(s)
            if k not in keys:
                keys.add(k)
                shapes.append(dict(shape=s, origin=text))
                if log:
                    log(f'  shape: {D.show(s)}   (from {text})')
    return shapes
