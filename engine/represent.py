"""Recover equivalent finite representations from Meta's checked local tables.

The solver sees the frozen statement and the question workspace. It never
sees a grading key. Failure to encode a factor leaves the native routes live.
"""
from functools import lru_cache

from inquiry.spaces import require, UNSUPPORTED
from meta.check import Task
import relations
import subset_graph
import quotient
from psolve.universal_discovery import Exhausted, Meter
from questions import graph


def applicable(task):
    if subset_graph.applicable(task) or quotient.applicable(task):
        return True
    if task.op not in ('term/maximum','term/minimum','term/count'):
        return False
    dom = task.args[1]
    if dom.op not in ('term/dom_sequences','term/dom_tuples'):
        return False
    # Decline obviously nonbinary domains before allocating a slice.
    alphabet = dom.args[0]
    return (alphabet.op=='term/dom_integers' and len(alphabet.args)==2
            and all(a.op=='term/const' and a.args[0].atom==i for i,a in enumerate(alphabet.args)))


def local_tables(task,m):
    require(all(tuple(d)==(0,1) for d in task.domains),'not a Boolean product')
    tables = []
    for axes,term,guard in task.factors:
        limit = (2 if guard else 1) if task.extreme else 5
        require(len(axes)<=limit,'wide local dependency')
        _,table = task.table(axes,term,guard,m)
        tables.append((axes,table,guard))
    return tables


def verify_graph(subject,a,m):
    """Replay a possibly cached optimum with independent include/exclude recursion."""
    w,edges = subject['weights'],subject['edges']
    m.pay('graph_certificate',len(w)+len(edges))
    chosen = a['chosen']
    require(type(a['value']) is int and type(chosen) is list
            and all(type(i) is int and 0<=i<len(w) and w[i]>0 for i in chosen)
            and len(set(chosen))==len(chosen)
            and sum(w[i] for i in chosen)==a['value'],'invalid graph certificate')
    adj = [0]*len(w)
    for i,j in edges:
        require(i not in chosen or j not in chosen,'conflicting selection')
        adj[i] |= 1<<j
        adj[j] |= 1<<i

    @lru_cache(maxsize=16384)
    def bound(mask):
        m.pay('graph_bound')
        if not mask:
            return 0
        bit = mask & -mask
        i = bit.bit_length()-1
        tail = mask ^ bit
        return max(bound(tail),w[i]+bound(tail & ~adj[i]))
    try:
        optimum = bound(sum(1<<i for i,x in enumerate(w) if x))
        require(optimum==a['value'],'unverified upper bound')
    finally:
        bound.cache_clear()


def optimise(tables,n,sign,exchange,goal,m):
    """Orient conflicting values as selected bits. Branch on incompatible orientations."""
    forbidden,score = [],[[0,0] for i in range(n)]
    constant = 0
    for axes,table,guard in tables:
        if guard:
            for x,v in table.items():
                if v is None:
                    forbidden.append(tuple(zip(axes,x)))
        elif not axes:
            constant += sign*table[()]
        else:
            for b in (0,1):
                score[axes[0]][b] += sign*table[(b,)]
    branches = 0

    def visit(fixed):
        nonlocal branches
        branches += 1
        require(branches<=31,'orientation search limit')
        fixed = fixed.copy()
        while True:
            m.pay('orient',1+n+len(forbidden))
            active = []
            for clause in forbidden:
                if any(i in fixed and fixed[i]!=v for i,v in clause):
                    continue
                remaining = [(i,v) for i,v in clause if i not in fixed]
                if not remaining:
                    return None
                if len(remaining)==1:
                    i,b = remaining[0]
                    fixed[i] = 1-b
                    break
                active.append(remaining)
            else:
                break
        orientation = {}
        edges = set()
        for pair in active:
            for i,b in pair:
                if orientation.setdefault(i,b)!=b:
                    goal.record('split',coordinate=i,prior=orientation[i],required=b)
                    left = visit({**fixed,i:0})
                    right = visit({**fixed,i:1})
                    return max((r for r in (left,right) if r is not None),default=None)
            edges.add((pair[0][0],pair[1][0]))
        baseline,weights = [],[]
        for i in range(n):
            zero = fixed.get(i,1-orientation.get(i,1))
            baseline.append(zero)
            weights.append(0 if i in fixed else max(0,score[i][1-zero]-score[i][zero]))
        subject = dict(weights=weights,edges=[list(e) for e in sorted(edges)])
        spec = graph.ask_spec(dict(kind='independent',subject=subject,pruning='mask'))
        answer = exchange.workspace(m).request(spec,goal,m)
        if answer is None:
            raise Exhausted
        verify_graph(subject,answer,m)
        start = constant+sum(score[i][v] for i,v in enumerate(baseline))
        for i in answer['chosen']:
            baseline[i] ^= 1
        total = 0
        for axes,table,guard in tables:
            m.pay('original_replay',1+len(axes))
            v = table[tuple(baseline[i] for i in axes)]
            require(v is not None,'original guard failed')
            if not guard:
                total += sign*v
        require(total==start+answer['value'],'objective mismatch')
        goal.record('verified_branch',question=goal.question,edges=len(edges),
                    complements=sorted(i for i,v in orientation.items() if not v))
        return total

    answer = visit({})
    require(answer is not None,'empty extremum')
    return sign*answer


def attempt(ctx,exchange,cap):
    tree = ctx['task']
    if subset_graph.applicable(tree):
        return subset_graph.attempt(ctx,exchange,cap)
    if quotient.applicable(tree):
        return quotient.attempt(ctx,exchange,cap)
    count = tree.op=='term/count'
    contract = 'binary_count' if count else 'binary_extremum'
    checker = 'local_truth_tables' if count else 'independent_and_original'
    goal = exchange.goal(ctx['task_digest'],contract,'represent','product search',checker)
    m = Meter(cap)
    try:
        task = Task(tree,m)
        tables = local_tables(task,m)
        n = len(task.domains)
        goal.record('decompose',m.paid,variables=n,factors=len(tables))
        if count:
            value = relations.count(tables,n,exchange,goal,m)
        else:
            value = optimise(tables,n,1 if tree.op=='term/maximum' else -1,exchange,goal,m)
        result = dict(status='candidate',kind='computed',answer=value)
    except (Exhausted,graph.Blocked,*UNSUPPORTED) as exc:
        reason = 'representation budget' if isinstance(exc,Exhausted) else str(exc)[:120]
        result = dict(status='no_candidate',reason=reason)
        goal.record('fallback',reason=reason)
    return dict(result,paid=m.paid,ledger=dict(m.count),evidence=dict(contract=contract,checker=checker))
