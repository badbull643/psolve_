"""Evolve a strategy for choosing moves on claims, scored on practice claims.

A strategy is a short list of rules. A rule names an obstruction kind, up to three
conditions on simple features of the stuck polynomial, and the moves to try first:

    ['sign', [['vars', '>=', 2], ['low', '=', 1]], ['shift', 'order']]

The first rule that matches decides the first moves. Others follow in the learned
first-move order (claim_policy.py), then the supplied order.

Search is a hill climb. A child changes the strategy in one or two ways and is
scored on the practice pool by finishing covers within a fixed allowance. No
answer key is used: a finished cover is the success signal, and the boundary
proves every claim that is later submitted. A child replaces the parent if it
finishes more claims, or the same claims with less work.

Practice can run out of difficulty. The engine then makes harder claims from the
pool by changing variables: v becomes v + w with a new w >= 0, v*v, or 2*v + 1.
The first keeps the claim's truth and adds a variable. The others may change it,
which does not matter because a finished cover settles the claim either way.
Variants the current strategy cannot finish join the practice set.

Two safeguards make search steadier. With guard=True a child must still finish
every practice claim its parent finished, and rules that never fired on practice
are dropped, since nothing tested them. study() runs several members, each on a
different part of the pool, and the solver follows a first move only when most
members agree (claim_policy.reader).

The generator of harder practice is part of the learning procedure, and it can be
searched too. A generator is a weighting of variable changes, a number of changes
in a row and a number of variants to keep. evolve_generator() trains a strategy
with each candidate on one half of the pool, then scores it on the other half and
on variants of that half made by a fixed reference generator. No answer key and no
test claim is used.

Proposals can come from failures. A claim the parent cannot finish leaves a trace
of the cells it got stuck on. A guided proposal writes a rule matching the most
frequent stuck outline and sends it to a different move. Two controls change one
part each: 'blind' draws conditions at random, 'random' accepts children by coin
flip after paying for the same evaluation.
"""
from collections import Counter
from hashlib import sha256
import json
import random

from inquiry.spaces import UNSUPPORTED, statement
from psolve.base_objects import Arena
from psolve.universal_discovery import Exhausted, Meter
import claims

RULES = 8
CONDITIONS = 3
POOL = 24
FIT = 40000                                     # allowance per practice claim
FEATURES = dict(vars=(1, 2, 3, 4), low=(1, 2, 3, 4), high=tuple(range(1, 10)), sym=(0, 1), mixed=(0, 1),
                even=(0, 1), homog=(0, 1))
OPS = ('=', '>=', '<=')


def features(q, sizes):
    p = q.p
    used = [i for i in range(len(sizes)) if sizes[i] != 1 and any(e[i] for e in p)]
    powers = [max(e[i] for e in p) for i in used] or [0]
    totals = {sum(e) for e in p}
    sym = any(all(p.get(swap(e, i, j)) == c for e, c in p.items() if any(e))
              for a, i in enumerate(used) for j in used[a+1:])
    return dict(vars=min(len(used), 4), low=min(min(powers), 4), high=min(max(powers), 9), sym=int(sym),
                mixed=int(any(sum(k > 0 for k in e) > 1 for e in p)), even=int(all(k % 2 == 0 for e in p for k in e)),
                homog=int(len(totals - {0}) == 1))


def swap(e, i, j):
    e = list(e)
    e[i], e[j] = e[j], e[i]
    return tuple(e)


def holds(condition, values):
    name, op, v = condition
    x = values[name]
    return x == v if op == '=' else x >= v if op == '>=' else x <= v


def match_index(strategy, q, sizes):
    values = None
    for i, (kind, conditions, moves) in enumerate(strategy):
        if kind != q.kind:
            continue
        values = values or features(q, sizes)
        if all(holds(c, values) for c in conditions):
            return i
    return None


def match(strategy, q, sizes):
    i = match_index(strategy, q, sizes)
    return None if i is None else strategy[i][2]


def validate(strategy):
    if type(strategy) is not list or len(strategy) > RULES:
        raise ValueError('invalid strategy')
    for rule in strategy:
        kind, conditions, moves = rule
        if (kind not in claims.CHOICES or type(conditions) is not list or len(conditions) > CONDITIONS
                or type(moves) is not list or not 1 <= len(moves) <= 3 or len(set(moves)) != len(moves)
                or any(m not in claims.CHOICES[kind] for m in moves)):
            raise ValueError('invalid strategy')
        for c in conditions:
            name, op, v = c
            if name not in FEATURES or op not in OPS or v not in FEATURES[name]:
                raise ValueError('invalid strategy')


TRANSFORMS = ('split', 'square', 'odd', 'neg', 'scale', 'shift', 'couple')
GENERATOR = dict(weights=dict(split=2, square=1, odd=1, neg=0, scale=0, shift=0, couple=0), depth=1, count=12)
REFERENCE = dict(weights={k: 1 for k in TRANSFORMS}, depth=2, count=12)
MEMBERS = 3


def initial():
    return dict(strategy=[], pool=[], practice=[], fitness=None, lineage=[], tried=0, serial=0)


def member():
    return dict(strategy=[], practice=[], fitness=None, lineage=[], tried=0, serial=0)


def check_generator(g):
    if (type(g) is not dict or set(g) != {'weights', 'depth', 'count'} or set(g['weights']) != set(TRANSFORMS)
            or any(type(v) is not int or not 0 <= v <= 4 for v in g['weights'].values())
            or not any(g['weights'].values()) or g['depth'] not in (1, 2, 3) or g['count'] not in (8, 12, 16)):
        raise ValueError('invalid generator')


def check(d):
    try:
        extra = set(d)-set(initial())
        if not set(initial()) <= set(d) or extra-{'members', 'generator'}:
            raise ValueError
        if 'generator' in d and d['generator'] is not None:
            check_generator(d['generator'])
        if type(d.get('members', [])) is not list or len(d.get('members', [])) > 5:
            raise ValueError
        for x in d.get('members', []):
            if set(x) != set(member()):
                raise ValueError
            validate(x['strategy'])
            if type(x['practice']) is not list or len(x['practice']) > POOL:
                raise ValueError
        if type(d['pool']) is not list or len(d['pool']) > POOL:
            raise ValueError
        validate(d['strategy'])
        if any(type(x) is not dict or set(x) != {'schema', 'kind', 'parameters', 'term'} for x in d['pool']):
            raise ValueError
        if type(d['practice']) is not list or len(d['practice']) > POOL or any(
                type(x) is not dict or set(x) != {'schema', 'kind', 'parameters', 'term'} for x in d['practice']):
            raise ValueError
        if type(d['lineage']) is not list or len(d['lineage']) > 32 or type(d['tried']) is not int:
            raise ValueError
    except (ValueError, TypeError, KeyError):
        raise ValueError('invalid claim strategy') from None


def remember(d, mission):
    """Keep recent claims as practice. Newest last."""
    item = {k: mission[k] for k in ('schema', 'kind', 'parameters', 'term')}
    if item in d['pool']:
        d['pool'].remove(item)
    d['pool'] = (d['pool']+[item])[-POOL:]
    d['practice'] = []
    d['fitness'] = None
    for x in d.get('members', []):
        x['practice'], x['fitness'] = [], None                         # the pool changed, so the old score no longer applies


# ---------------------------------------------------------------- harder practice

def chain(term):
    import ast
    root = ast.parse(term, mode='eval').body
    levels, op = [], None
    while isinstance(root, ast.Call) and getattr(root.func, 'id', None) in ('forall', 'exists') \
            and op in (None, root.func.id) and len(root.args) == 3:
        op = root.func.id
        levels.append(root.args[:2])
        root = root.args[2]
    return op, levels, root


def variant(rng, mission):
    """One change of variable, or None. Only the claim text changes."""
    import ast
    op, levels, body = chain(mission['term'])
    if not op or not levels:
        return None
    names = [v.id for v, _ in levels]
    i = rng.randrange(len(levels))
    var, dom = levels[i]
    low, high = dom.args
    unbounded = isinstance(high, ast.Constant) and high.value is None
    kind = rng.choice(['split', 'split', 'square', 'odd'])
    if kind == 'split' and (not unbounded or len(levels) >= 4):
        return None
    if kind == 'square' and not (isinstance(low, ast.Constant) and type(low.value) is int and low.value >= 0):
        return None
    fresh = next(c for c in 'pqrsuvwxyz' if c not in names and c not in mission['parameters'])
    replacement = {'split': f'({var.id}+{fresh})', 'square': f'({var.id}*{var.id})', 'odd': f'(2*{var.id}+1)'}[kind]

    class Swap(ast.NodeTransformer):
        def visit_Name(self, node):
            return ast.parse(replacement, mode='eval').body if node.id == var.id else node
    new = ast.unparse(Swap().visit(ast.parse(ast.unparse(body), mode='eval')).body)
    # Later ranges may mention the variable too.
    parts = []
    for j, (v, d) in enumerate(levels):
        text = ast.unparse(d) if j <= i else ast.unparse(Swap().visit(ast.parse(ast.unparse(d), mode='eval')).body)
        parts.append((v.id, text))
        if j == i and kind == 'split':
            parts.append((fresh, 'integers(0,None)'))
    for v, d in reversed(parts):
        new = f'{op}({v},{d},{new})'
    return dict(mission, term=new)


def transform(rng, mission, kind):
    """Apply one named change of variable to a random variable, or return None."""
    import ast
    op, levels, body = chain(mission['term'])
    if not op or not levels:
        return None
    names = [v.id for v, _ in levels]
    i = rng.randrange(len(levels))
    var, dom = levels[i]
    low, high = dom.args

    def empty(x):
        return isinstance(x, ast.Constant) and x.value is None
    fresh = next(c for c in 'pqrsuvwxyz' if c not in names and c not in mission['parameters'])
    if kind == 'split' and (not empty(high) or len(levels) >= 4):
        return None
    if kind == 'square' and not (isinstance(low, ast.Constant) and type(low.value) is int and low.value >= 0):
        return None
    if kind == 'neg' and not (empty(low) and empty(high)):
        return None
    if kind == 'couple' and i == 0:
        return None
    other = names[rng.randrange(i)] if kind == 'couple' else None
    replacement = dict(split=f'({var.id}+{fresh})', square=f'({var.id}*{var.id})', odd=f'(2*{var.id}+1)',
                       neg=f'(-{var.id})', scale=f'(3*{var.id})', shift=f'({var.id}+1)', couple=f'({var.id}+{other})')[kind]

    class Swap(ast.NodeTransformer):
        def visit_Name(self, node):
            return ast.parse(replacement, mode='eval').body if node.id == var.id else node
    new = ast.unparse(Swap().visit(ast.parse(ast.unparse(body), mode='eval')).body)
    parts = []
    for j, (v, dm) in enumerate(levels):
        text = ast.unparse(dm) if j <= i else ast.unparse(Swap().visit(ast.parse(ast.unparse(dm), mode='eval')).body)
        parts.append((v.id, text))
        if j == i and kind == 'split':
            parts.append((fresh, 'integers(0,None)'))
    for v, dm in reversed(parts):
        new = f'{op}({v},{dm},{new})'
    return dict(mission, term=new)


def generated(rng, mission, gen):
    kinds = [k for k in TRANSFORMS if gen['weights'][k]]
    out = mission
    for _ in range(gen['depth']):
        kind = rng.choices(kinds, [gen['weights'][k] for k in kinds])[0]
        out = transform(rng, out, kind)
        if out is None:
            return None
    return out


def harder(d, table, m, rng, count=12, tries=60, gen=None, strategy=None):
    """Variants of the pool which the current strategy does not finish. gen=None keeps the original generator."""
    out, seen = [], {x['term'] for x in d['pool']}
    if gen is not None:
        count, tries = gen['count'], 5*gen['count']
    strategy = d['strategy'] if strategy is None else strategy
    for _ in range(tries):
        if len(out) >= count or not d['pool']:
            break
        m.pay('strategy_variant')
        base = rng.choice(d['pool'])
        try:
            v = variant(rng, base) if gen is None else generated(rng, base, gen)
            if v is None or v['term'] in seen or len(v['term']) > 600:
                continue
            seen.add(v['term'])
            start = prepared(v, m)
        except (SyntaxError, TypeError, *UNSUPPORTED):
            continue
        if start[2] is None:
            continue
        if score(strategy, table, [start], m)[0] == 0:
            out.append((v, start))
    return out


# ---------------------------------------------------------------- scoring

def prepared(mission, m):
    task = statement(Arena(m), mission)
    return claims.prepare(task, m)


def score(strategy, table, starts, m, stop=None, must=(), hits=None):
    """(finished, work, stuck outlines, finished indices) on the pool. Return None once
    failures exceed stop, or as soon as a claim listed in must fails."""
    import claim_policy
    finished = work = failures = 0
    stuck = Counter()
    done = []
    for index, start in enumerate(starts):
        before = m.paid
        neutral, predicate, cells = start
        trace = []
        ok = True
        try:
            claims.within(FIT, m, lambda sub: claims.cover(cells, neutral, predicate, sub,
                          claims.by_policy(claim_policy.reader(table, strategy=strategy, hits=hits)), trace))
        except claims.FAILED as err:
            if m.paid >= m.cap:
                raise Exhausted
            ok = False
        work += m.paid-before if ok else FIT
        if ok:
            finished += 1
            done.append(index)
        else:
            if index in must:
                return None
            failures += 1
            for _, q, name, cell in trace[-40:]:
                stuck[json.dumps([q.kind, features(q, cell[1]), name], sort_keys=True)] += 1
            if stop is not None and failures > stop:
                return None
    return finished, work, stuck, done


# ---------------------------------------------------------------- variation

def guided_rule(rng, stuck, used):
    """Match the most frequent stuck outline and send it elsewhere."""
    if not stuck:
        return None
    common = [k for k, _ in stuck.most_common(5)]
    kind, values, name = json.loads(rng.choice(common))
    keys = rng.sample(sorted(values), rng.randrange(1, CONDITIONS+1))
    conditions = [[k, '=', values[k]] for k in sorted(keys)]
    others = [x for x in claims.CHOICES[kind] if x != name and x not in used]
    if not others:
        return None
    moves = [rng.choice(others)]
    if rng.random() < .5:
        rest = [x for x in claims.CHOICES[kind] if x not in moves]
        moves.append(rng.choice(rest))
    return [kind, conditions, moves]


def blind_rule(rng):
    kind = rng.choice(sorted(claims.CHOICES))
    conditions = []
    for k in sorted(rng.sample(sorted(FEATURES), rng.randrange(1, CONDITIONS+1))):
        conditions.append([k, rng.choice(OPS), rng.choice(FEATURES[k])])
    moves = rng.sample(claims.CHOICES[kind], rng.randrange(1, 3))
    return [kind, conditions, moves]


def mutate(rng, strategy, stuck, guided):
    s = json.loads(json.dumps(strategy))
    for _ in range(rng.choice((1, 1, 2))):
        options = ['add', 'add']+(['drop', 'move', 'condition', 'value', 'swap'] if s else [])
        action = rng.choice(options)
        if action == 'add' and len(s) < RULES:
            rule = guided_rule(rng, stuck, []) if guided and rng.random() < .8 else None
            rule = rule or blind_rule(rng)
            s.insert(rng.randrange(len(s)+1), rule)
        elif action == 'drop':
            s.pop(rng.randrange(len(s)))
        elif action == 'move':
            r = rng.choice(s)
            options = [x for x in claims.CHOICES[r[0]] if x not in r[2]]
            if options:
                r[2][rng.randrange(len(r[2]))] = rng.choice(options)
        elif action == 'condition':
            r = rng.choice(s)
            if r[1] and (len(r[1]) == CONDITIONS or rng.random() < .5):
                r[1].pop(rng.randrange(len(r[1])))
            else:
                k = rng.choice([k for k in sorted(FEATURES) if k not in {c[0] for c in r[1]}])
                r[1].append([k, rng.choice(OPS), rng.choice(FEATURES[k])])
                r[1].sort()
        elif action == 'value':
            r = rng.choice(s)
            if r[1]:
                c = rng.choice(r[1])
                c[2] = rng.choice(FEATURES[c[0]])
                c[1] = rng.choice(OPS) if rng.random() < .3 else c[1]
        elif action == 'swap' and len(s) > 1:
            i = rng.randrange(len(s)-1)
            s[i], s[i+1] = s[i+1], s[i]
    validate(s)
    return s


# ---------------------------------------------------------------- search

def evolve(d, table, cap, *, proposals='guided', selection='fitness', guard=False, salt=None, gen=None):
    """Spend up to cap improving d['strategy'] on d['pool']. Every evaluation is charged.
    The defaults reproduce the second comparison. See the module notes for guard."""
    m = Meter(cap)
    log = dict(children=0, adopted=0)
    try:
        if not d['pool']:
            return dict(log, work=0, ledger={})
        m.pay('strategy_record', 1+len(d['pool']))
        starts = []
        for mission in d['pool']:
            try:
                start = prepared(mission, m)
            except (TypeError, *UNSUPPORTED):
                continue
            if start[2] is not None:
                starts.append(start)
        key = [d['serial'], d['pool'], proposals, selection]+([salt, gen] if guard or salt is not None or gen else [])
        seed = sha256(json.dumps(key, sort_keys=True).encode()).digest()
        rng = random.Random(seed)
        if d['fitness'] is None and not d['practice']:
            made = harder(d, table, m, rng, gen=gen)
            d['practice'] = [v for v, _ in made]
            starts += [s for _, s in made]
            log['made'] = len(made)
        elif d['practice']:
            for mission in d['practice']:
                try:
                    starts.append(prepared(mission, m))
                except (TypeError, *UNSUPPORTED):
                    pass
        if d['fitness'] is None or (guard and len(d['fitness']) < 4):
            finished, work, stuck, done = score(d['strategy'], table, starts, m)
            d['fitness'] = [finished, work, [[k, v] for k, v in stuck.most_common(12)], done]
        while True:
            finished, work, stuck = d['fitness'][0], d['fitness'][1], Counter(dict(map(tuple, d['fitness'][2])))
            child = mutate(rng, d['strategy'], stuck, proposals == 'guided')
            d['tried'] += 1
            log['children'] += 1
            hits = Counter()
            if guard:
                result = score(child, table, starts, m, must=set(d['fitness'][3]), hits=hits)
            else:
                stop = len(starts)-finished if selection == 'fitness' else None
                result = score(child, table, starts, m, stop)
            if result is None:
                continue
            better = (result[0], -result[1]) > (finished, -work)
            if selection == 'random':
                better = rng.random() < .5
            if better and guard:
                # Rules that never fired change nothing on practice and were never tested.
                child = [rule for i, rule in enumerate(child) if hits[i]]
            if better and child != d['strategy']:
                d['serial'] += 1
                d['lineage'] = (d['lineage']+[dict(serial=d['serial'], finished=result[0], work=result[1],
                                                   strategy=child)])[-32:]
                d['strategy'] = child
                d['fitness'] = [result[0], result[1], [[k, v] for k, v in result[2].most_common(12)], result[3]]
                log['adopted'] += 1
    except Exhausted:
        pass
    log.update(finished=d['fitness'] and d['fitness'][0], pool=len(d['pool']), practice=len(d['practice']),
               rules=len(d['strategy']))
    return dict(log, work=m.paid, ledger=dict(m.count))


# ---------------------------------------------------------------- stable study and generator search

def parts(pool, k):
    """Member i learns from the claims whose index is not i modulo k."""
    if k < 2 or len(pool) < 3:
        return [pool]*k
    return [[x for j, x in enumerate(pool) if j % k != i] for i in range(k)]


def study(d, table, cap, *, members=MEMBERS, meta=0, meta_selection='fitness', proposals='guided'):
    """Guarded search over several members. meta spends that much first on choosing a generator."""
    m = Meter(cap)
    log = dict(members=[])
    try:
        if not d['pool']:
            return dict(log, work=0, ledger={})
        m.pay('strategy_record', 1+len(d['pool']))
        gen = d.get('generator')
        if meta:
            budget = min(meta, m.cap-m.paid)
            r = evolve_generator(d, table, budget, selection=meta_selection)
            m.pay('generator_search', r['work'])
            gen = d['generator'] = r['generator']
            log['generator'] = {k: v for k, v in r.items() if k != 'ledger'}
        crew = d.setdefault('members', [])
        while len(crew) < members:
            crew.append(member())
        del crew[members:]
        pools = parts(d['pool'], members)
        for i, x in enumerate(crew):
            share = (m.cap-m.paid)//(members-i)
            view = dict(x, pool=pools[i])
            r = evolve(view, table, share, proposals=proposals, guard=True, salt=i, gen=gen)
            m.pay('member_search', r['work'])
            for k in member():
                x[k] = view[k]
            log['members'].append({k: v for k, v in r.items() if k != 'ledger'})
    except Exhausted:
        pass
    return dict(log, work=m.paid, ledger=dict(m.count))


def mutate_generator(rng, gen):
    g = json.loads(json.dumps(gen))
    for _ in range(rng.choice((1, 2))):
        action = rng.choice(['weight', 'weight', 'weight', 'depth', 'count'])
        if action == 'weight':
            g['weights'][rng.choice(TRANSFORMS)] = rng.randrange(5)
        elif action == 'depth':
            g['depth'] = rng.choice([x for x in (1, 2, 3) if x != g['depth']])
        else:
            g['count'] = rng.choice([x for x in (8, 12, 16) if x != g['count']])
    if not any(g['weights'].values()):
        g['weights'][rng.choice(TRANSFORMS)] = 1
    check_generator(g)
    return g


def evolve_generator(d, table, cap, *, selection='fitness', trials=6):
    """Choose a practice generator. A candidate trains a guarded strategy on half of the pool;
    the strategy is scored on the other half and on reference variants of it."""
    m = Meter(cap)
    log = dict(candidates=[], adopted=0)
    best = dict(GENERATOR, weights=dict(GENERATOR['weights']))
    try:
        pool = d['pool']
        train, held = pool[0::2], pool[1::2]
        rng = random.Random(sha256(json.dumps(['generator', pool], sort_keys=True).encode()).digest())
        held_starts = []
        for mission in held:
            try:
                start = prepared(mission, m)
            except (TypeError, *UNSUPPORTED):
                continue
            if start[2] is not None:
                held_starts.append(start)
        probe = harder(dict(pool=held, strategy=[]), table, m, rng, gen=REFERENCE)
        checks = held_starts+[s for _, s in probe]
        log['probe'] = len(probe)
        per = (m.cap-m.paid)//(trials+1)

        def trial(gen):
            view = dict(initial(), pool=train)
            r = evolve(view, table, min(per, m.cap-m.paid), guard=True, salt='generator', gen=gen)
            m.pay('generator_trial', r['work'])
            got = score(view['strategy'], table, checks, m)
            log['candidates'].append(dict(generator=gen, finished=got[0], work=got[1], rules=len(view['strategy'])))
            return got[0], -got[1]
        parent = trial(best)
        while True:
            child = mutate_generator(rng, best)
            fit = trial(child)
            adopt = fit > parent if selection == 'fitness' else rng.random() < .5
            if adopt:
                best, parent = child, fit
                log['adopted'] += 1
    except Exhausted:
        pass
    return dict(log, generator=best, work=m.paid, ledger=dict(m.count))
