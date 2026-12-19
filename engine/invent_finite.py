"""Synthesize summaries that preserve future tests or the value of a suffix."""
from collections import Counter
from itertools import product

import interfaces as I
import own_cases as C
from invention import need


def rank_fold(lab, p, ends):
    n = len(ends)
    def order_only(t):
        lab.m.pay('check_order')
        if t.op in ('term/eq', 'term/ne', 'term/lt', 'term/le') and all(
                u.op == 'term/index' and u.args[0] is p.task.args[0] for u in t.args):
            # Projection.reads has already evaluated each index with no object.
            return all(order_only(u.args[1]) for u in t.args)
        return t is not p.task.args[0] and t.op != 'prog/fold' and all(order_only(u) for u in t.args)

    need(n and all(max(scope)-min(scope) <= 1 and order_only(t)
                   for scope, _, t, _, _ in p.checks if scope), 'nonlocal or absolute read')
    def candidates():
        x, y = lab.var('x'), lab.var('y')
        yield lab.const(0)
        for op in ('eq', 'ne', 'lt', 'le'):
            for a, b in ((x, y), (y, x)):
                yield C.plan(lab.a, lab.t('count', y, lab.var('free'), lab.t(op, a, b)))

    code, rep = {}, {}
    def verify(tree):
        code.clear()
        rep.clear()
        for size in range(n):
            for cut in range(size+1):
                lab.m.pay('canonical', size+1)
                free = tuple(x for x in range(size+1) if x != cut)
                value = lab.apply(tree, free=free, x=cut)
                if (size, value) in rep:
                    return dict(remaining=size, indistinguishable=[rep[size, value], cut], code=value)
                code[size, cut] = value
                rep[size, value] = cut

    lab.discover('order summary', dict(obstruction='used-set growth', choices=n),
                 candidates(), verify, 'Only adjacent comparisons are read. Every cut is distinguished '
                 'at each size. All candidate predicates are invariant under increasing relabelling.')
    layer = Counter(code[n-1, j] for j in range(n))
    # The first position may also carry position-only or reflexive tests.
    if not all(p.valid(c, {0: 0}) for c in ends[0]):
        return 0
    for i in range(1, n):
        size = n-i
        new = Counter()
        allow = [all(p.valid(c, {i-1: 0, i: 1}) for c in ends[i]),
                 all(p.valid(c, {i-1: 1, i: 0}) for c in ends[i])]
        for key, multiplicity in layer.items():
            cut = rep[size, key]
            for j in range(size):
                lab.m.pay('rank_transition', 3)
                if allow[j < cut]:
                    new[code[size-1, j]] += multiplicity
        layer = new
    lab.detail.update(canonical_cuts=len(rep))
    return sum(layer.values())


def selector(lab, maximize, witness):
    x, y = lab.var('x'), lab.var('y')
    def candidates():
        yield x
        yield y
        for op, a, b, c, d in product(('eq', 'lt', 'le'), (x,y), (x,y), (x,y), (x,y)):
            if a is not b and c is not d:
                yield lab.t('if', lab.t(op, a, b), c, d)
    def verify(tree):
        for a, b in ((-1, 0), (0, -1), (0, 0)):
            value = lab.apply(tree, x=a, y=b)
            if any((value < v if maximize else value > v) for v in (a,b)):
                return dict(x=a, y=b, lost_to=b if value == a else a)
    return lab.discover('dominance selection', witness, candidates(), verify,
                        'The grammar only compares and selects its two inputs. All three orders are '
                        'checked. Adding a common future contribution preserves order.')


def score_fold(lab, p, ends):
    need(p.objective is not None and len(p.fields)==1 and p.fields[0][0] is p.objective
         and not p.final and p.cardinality is None, 'objective is not independently additive')
    weights = p.fields[0][1]
    last = list(range(len(ends)))
    for i, group in enumerate(ends):
        for scope, *_ in group:
            for j in scope:
                last[j] = max(last[j], i)
    if p.objective.op == 'term/card' and any(j-i > 12 for i,j in enumerate(last)):
        from invent_conflicts import hyperedges
        return hyperedges(lab, p)
    kept, layer, op = (), {(): 0}, None
    lab.detail.update(peak=1, merges=0)
    for i, group in enumerate(ends):
        new = {}
        live = tuple(j for j in kept+(i,) if last[j] > i)
        for values, score in layer.items():
            lab.m.pay('state', len(kept)+1)
            env = dict(zip(kept, values))
            for choice in p.choices:
                lab.m.pay('decision', 2)
                env[i] = choice
                if not all(p.valid(c, env) for c in group):
                    continue
                key = tuple(env[j] for j in live)
                value = score + (weights[i] if choice else 0)
                if key in new and new[key] != value:
                    if op is None:
                        op = selector(lab, p.task.op == 'term/maximum',
                                      dict(obstruction='same remaining reads, different scores',
                                           step=i, live=live, scores=[new[key], value]))
                    value = lab.apply(op, x=new[key], y=value)
                    lab.detail['merges'] += 1
                new[key] = value
        layer, kept = new, live
        lab.detail['peak'] = max(lab.detail['peak'], len(new))
    need(() in layer and op is not None, 'no objective collision')
    return layer[()]


def repair_finite(lab):
    q = lab.task
    need(q.args[1].op in ('term/dom_permutations', 'term/dom_subsets'), 'no subset or permutation')
    p = I.Projection(q, 0)
    p.m, p.r, p.arena = lab.m, I.Reader(lab.m), lab.a
    p.split(p.domain(), {})
    ends = [[] for _ in p.coords]
    for c in p.checks:
        if c[0]:
            ends[max(c[0])].append(c)
        else:
            need(p.valid(c, {}), 'infeasible')
    if p.unique:
        from invent_conflicts import solve_conflicts
        if any(scope and max(scope)-min(scope) > 1 for scope,*_ in p.checks):
            return solve_conflicts(lab, p)
        return rank_fold(lab, p, ends)
    return score_fold(lab, p, ends)
