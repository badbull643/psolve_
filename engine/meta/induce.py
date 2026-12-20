"""Enumerate observational questions, design separating interventions, then
induce a *generator* of new decision rules. No training references enter here.
"""
from itertools import combinations

from psolve import base_objects as B
from psolve.universal_discovery import Meter, Exhausted
from inquiry import lab
from inquiry.spaces import statement, require, UNSUPPORTED
from .check import Task
from .program import World, ask, generate, validate, rewrite, objective, rollout, observe, MEASURES, EXPAND

MAX_STUDY = 1_600_000
LIMIT = 8


def initial():
    return dict(format=1, history=[], lessons=[], policy=None, generator=None, uses=0)


def wire(w):
    return [list(w.sizes), [sorted(s) for s in w.scopes]]


def recover(record):
    sizes, scopes = record
    require(2 <= len(sizes) <= 64 and all(type(n) is int and 1 <= n <= 32 for n in sizes)
            and len(scopes) <= 256, 'bad experiment size')
    active = frozenset(range(len(sizes)))
    require(all(set(s) <= active for s in scopes), 'bad experiment scope')
    return World(tuple(sizes),tuple(map(frozenset,scopes)),active)


def check(data):
    if data['format'] != 1 or max(len(data['history']),len(data['lessons'])) > LIMIT:
        raise ValueError('invalid meta state')
    for w in data['lessons']:
        recover(w)
    for key in ('generator','policy'):
        if data[key]:
            validate(B.Arena().unpack(data[key]))


def grammar(a, seeds):
    """Close the typed incidence vocabulary under joins and differences.
    Build observations over previously unseen relations, including second hops.
    """
    yield from seeds
    here = a.call('here')
    yield a.call('index')
    current = here
    for _ in range(2):
        rows = a.call('touch',current)
        more = a.call('cover',rows)
        yield a.call('occurrences',rows)
        for s in (current,more,a.call('omit',more,current),a.call('omit',a.call('all'),more)):
            for op in ('size','volume'):
                yield a.call(op,s)
        current = more


def discriminate(a, w, seeds, round_id):
    """Construct coordinate questions on the actual world, not a fixed feature table."""
    m = a.m
    cache = {}
    seen, basis = set(), []

    def novel(q):
        values = [ask(q,w,i,m,cache) for i in sorted(w.active)]
        m.pay('alias',len(values))
        ranks = {v:i for i,v in enumerate(sorted(set(values)))}
        key = tuple(ranks[v] for v in values)
        if len(ranks) == 1 or key in seen:
            return False
        seen.add(key)
        return True

    for q in grammar(a,seeds):
        if novel(q):
            basis.append(q)
            yield q
    # Recombine observations, changing the starting point on each lesson.
    if basis:
        offset = round_id % len(basis)
        basis = basis[offset:]+basis[:offset]
    for x,y in combinations(basis,2):
        for op in EXPAND:
            if op != 'then' and 'then' in (x.op,y.op):
                continue
            q = a.call(op,x,y)
            if novel(q):
                yield q


def variants(w, m):
    """Synthetic challenge worlds. Hold back a simultaneous intervention."""
    n = len(w.sizes)
    m.pay('intervene', 3*(n+sum(map(len,w.scopes))))
    shift = {i:(3+i)%n for i in w.active}
    permuted = tuple(frozenset(shift[i] for i in s) for s in w.scopes)
    sizes = tuple(1+(i*7+v)%4 for i,v in enumerate(w.sizes))
    return (World(w.sizes,permuted,w.active), World(sizes,w.scopes,w.active),
            World(sizes,permuted,w.active))


def leaves(p):
    if p.op == 'hypothesis':
        yield p.args[0]
    else:
        for child in p.args[:1 if p.op in ('vary','swap') else 2]:
            yield from leaves(child)


def experiment_space(a):
    """Generate trace observations. Aggregate across steps or transform step values."""
    primitive = [a.call(k) for k in MEASURES]
    yield from primitive
    for key in primitive:
        yield a.call('peak',key)
    for x,y in combinations(primitive,2):
        yield a.call('gap',x,y)
        yield a.call('peak',a.call('gap',x,y))


def invent(a, data, w, events):
    m = a.m
    archive = [recover(r) for r in data['lessons'][-3:]]
    changed, resized, hidden = variants(w,m)
    fit = [w, changed, resized] + archive
    old = [a.unpack(data[k]) for k in ('policy','generator') if data[k]]
    seeds = list(dict.fromkeys(q for p in old for q in leaves(p)))
    memo = {}

    def trial(q, env):
        k = q,env
        if k not in memo:
            order, trace = rollout(q,env,m)
            memo[k] = order,trace,objective(trace,m)
        return memo[k]

    # Record the question, its separating variables and the predicted expense.
    proposals = []
    for q in discriminate(a,w,seeds,len(data['history'])):
        if len(proposals) >= 21:
            break
        order, _, cost = trial(q,w)
        proposals.append((cost,len(B.show(q)),q))
        events.append(dict(action='ask', question=B.show(q), first=order[0], estimate=cost))
    require(proposals, 'no separating observation')
    proposals.sort(key=lambda e:e[:2])
    pool = list(dict.fromkeys(seeds+[t[2] for t in proposals[:7]]))[:10]
    # Compare normalised regret across the same tasks. A costly outlier must
    # not hide all the others. Evaluation here is structural, never a grade.
    floors = [min(trial(q,v)[2] for q in pool) for v in fit]

    def regret(values):
        return sum(10000*c//max(1,b) for c,b in zip(values,floors))

    def single(q):
        return regret([trial(q,v)[2] for v in fit])

    # Induce higher-order operators. A proposal is an executable edit of an
    # existing hypothesis. Give the two most promising programs new sites.
    pool.sort(key=lambda q:(single(q),len(B.show(q))))
    creates = {}
    here = a.call('here')
    other = a.call('omit',a.call('all'),here)
    more = a.call('cover',a.call('touch',here))
    for proposal in pool[:2]:
        parent = a.call('hypothesis',proposal)
        edits = [a.call('swap',parent)] + [
            a.call('vary',parent,site) for site in (other,more,a.call('meet',more,other))]
        for edit in edits:
            child = rewrite(a,proposal,edit)
            if child in pool or len(B.show(child))>190:
                continue
            if trial(child,w)[2] <= trial(proposal,w)[2]:
                creates[child] = edit
                pool.append(child)
                events.append(dict(action='edit',rule=B.show(edit),result=B.show(child)))
    pool.sort(key=lambda q:(single(q),len(B.show(q))))
    best = pool[0]
    baseline = a.call('hypothesis',best)
    def maker(q):
        return creates[q] if q in creates else a.call('hypothesis',q)
    # Find questions with complementary errors, then learn which outcome
    # of an intervention predicts a useful change. Tie-break by source size.
    candidates = []
    for left,right in combinations(pool[:6],2):
        pairs = [(trial(left,v),trial(right,v)) for v in fit]
        if all(x[0] == y[0] for x,y in pairs):
            continue
        for e in experiment_space(a):
            values = []
            for x,y in pairs:
                u,v = (sum(observe(e,r[1],m)) for r in (x,y))
                values.append(x[2] if u<=v else y[2])
            candidates.append((regret(values),len(B.show(e)),left,right,e))
    candidates.sort(key=lambda t:t[:2])
    events.append(dict(action='design', tested=len(candidates), contexts=len(fit),
                       policy=B.show(best), regret=single(best)))
    # Build adaptive discovery programs. Try both selection and induction of
    # new questions, including competition with a previously learned method.
    finalists = []
    seen = set()
    for _,_,x,y,e in candidates:
        if (x,y) in seen:
            continue
        seen.add((x,y))
        for op in ('refine','compare'):
            finalists.append(a.call(op,maker(x),maker(y),e))
        if len(seen)>=2:
            break
    if len(old)>1:
        finalists.append(old[1])
        if candidates and len(B.show(old[1])) < 300:
            finalists.append(a.call('compare',baseline,old[1],candidates[0][4]))
    # Challenge shortlisted procedures independently on an intervention
    # withheld from design. Retain a previously available safe policy.
    def evaluate(p):
        start = m.paid
        logs = []
        costs = [objective(generate(a,p,v,logs)[2],m) for v in fit]
        size = m.paid-start
        return regret(costs),size

    ranked = []
    for p in finalists:
        try:
            validate(p)
        except UNSUPPORTED:
            continue
        loss,size = evaluate(p)
        ranked.append((loss,size,p))
    ranked.sort(key=lambda t:t[:2])
    chosen = baseline
    if ranked:
        loss,size,p = ranked[0]
        base_cost = trial(best,hidden)[2]
        log = []
        measured = objective(generate(a,p,hidden,log)[2],m)
        accepted = loss <= single(best) and measured <= base_cost
        events.append(dict(action='challenge', program=B.show(p), predicted=loss,
                           policy_cost=base_cost, learned_cost=measured, accepted=accepted,
                           experiments=log))
        if accepted:
            chosen = p
    validate(baseline)
    return baseline,chosen


def train(data, mission, source, cap):
    m = Meter(min(MAX_STUDY,cap))
    a = B.Arena(m)
    events = []
    try:
        t = statement(a,mission)
        require(lab.identity(a,t)==source, 'source mismatch')
        w = World.create(Task(t,m))
        require(source not in data['history'],'source already inspected')
        policy,generator = invent(a,data,w,events)
        record = dict(policy=a.pack(policy),generator=a.pack(generator))
        events.append(dict(action='promote',program=B.show(generator),
                           changed=data['generator']!=record['generator']))
        data.update(record, lessons=(data['lessons']+[wire(w)])[-LIMIT:],
                    history=(data['history']+[source])[-LIMIT:])
    except (Exhausted,*UNSUPPORTED) as err:
        events.append(dict(action='defer',reason='study ceiling' if isinstance(err,Exhausted) else str(err)))
    return dict(work=m.paid,ledger=dict(m.count),events=events,source=source)
