"""Recover a conflict graph from a universal condition on an unrestricted subset."""
import own_cases as C
from inquiry.spaces import interval, require, UNSUPPORTED
from psolve.universal_discovery import Exhausted, Meter
from questions import graph


def applicable(tree):
    return (tree.op=='term/maximum' and len(tree.args)==4
            and tree.args[1].op=='term/dom_subsets' and tree.args[2].op=='term/card'
            and tree.args[3].op=='term/forall')


def compile_graph(tree,m):
    """Check all ordered pairs, including the diagonal and asymmetric guards."""
    require(applicable(tree),'need maximum subset cardinality')
    s,domain,score,outer = tree.args
    ground,k = domain.args
    require(k.op=='term/const' and k.args[0].atom is None and score.args==(s,),
            'fixed size or unrelated objective')
    lo,hi = interval(ground,m)
    require(1<=hi-lo+1<=128,'subset size')
    x,d1,inner = outer.args
    require(d1 is s and inner.op=='term/forall','expected two subset quantifiers')
    y,d2,predicate = inner.args
    require(d2 is s and all(t.op=='term/var' for t in (s,x,y)) and len({s,x,y})==3,
            'distinct bindings over the same subset needed')

    def guard(t):
        m.pay('guard_scope')
        if t in (x,y):
            return
        if t.op=='term/const':
            v = t.args[0].atom
            require(type(v) in (bool,int) and v.bit_length()<=48,'large literal')
            return
        require(t.op in (*C.ELEMENTARY,'term/mod','term/floordiv','term/neg','term/abs',
                         'term/if','term/and','term/or','term/not'),'nonlocal predicate')
        for c in t.args:
            guard(c)
    guard(predicate)
    vm = C.Run(m)
    vertices = list(range(lo,hi+1))
    blocked = [0]*len(vertices)
    for i,a in enumerate(vertices):
        for j,b in enumerate(vertices):
            m.pay('ordered_pair')
            ok = vm.value(predicate,{x.args[0].atom:a,y.args[0].atom:b})
            require(type(ok) is bool,'Boolean pair condition needed')
            if not ok:
                blocked[i] |= 1<<j
                blocked[j] |= 1<<i
    live = [i for i,row in enumerate(blocked) if not row>>i & 1]
    m.pay('induced_graph',len(vertices)+len(live)**2)
    return ([vertices[i] for i in live],
            [sum(1<<j for j,k in enumerate(live) if blocked[i]>>k & 1) for i in live])


def check_cover(rows,chosen,groups,m):
    """Equal independent and clique-cover bounds certify the exact maximum."""
    full = (1<<len(rows))-1
    require(type(chosen) is int and 0<=chosen<=full and chosen.bit_count()==len(groups),
            'unequal bounds')
    covered = 0
    for g in groups:
        m.pay('cover_group')
        require(type(g) is int and 0<g<=full and not covered & g,'invalid partition')
        covered |= g
        rest = g
        while rest:
            bit = rest & -rest
            m.pay('cover_vertex')
            row = rows[bit.bit_length()-1]
            require(not (g ^ bit) & ~row,'nonclique')
            require(not (chosen & bit and chosen & row),'infeasible selection')
            rest ^= bit
    require(covered==full,'missing vertex')


def bounds(rows,m):
    n = len(rows)
    best,groups = 0,[1<<i for i in range(n)]
    for order in (range(n),range(n-1,-1,-1),sorted(range(n),key=lambda i:rows[i].bit_count())):
        m.pay('cover_order',n*(1+n.bit_length()))
        selected,cliques = 0,[]
        for i in order:
            m.pay('greedy_choice')
            if not selected & rows[i]:
                selected |= 1<<i
            for j,g in enumerate(cliques):
                m.pay('clique_fit')
                if g & rows[i]==g:
                    cliques[j] |= 1<<i
                    break
            else:
                cliques.append(1<<i)
        if selected.bit_count()>best.bit_count():
            best = selected
        if len(cliques)<len(groups):
            groups = cliques
        if best.bit_count()==len(groups):
            break
    return best,groups


def attempt(ctx,exchange,cap):
    from represent import verify_graph
    m = Meter(cap)
    goal = exchange.goal(ctx['task_digest'],'subset_cardinality','represent',
                         'pair constraints','subset_graph.check_cover or represent.verify_graph')
    ev = dict(contract=goal.contract)
    try:
        labels,rows = compile_graph(ctx['task'],m)
        n = len(rows)
        chosen,groups = bounds(rows,m)
        goal.record('graph_bounds',m.paid,vertices=n,edges=sum(r.bit_count() for r in rows)//2,
                    lower=chosen.bit_count(),upper=len(groups))
        if chosen.bit_count()==len(groups):
            check_cover(rows,chosen,groups,m)
            ev.update(proof='clique_cover',cliques=[[x for i,x in enumerate(labels) if g>>i & 1]
                                                    for g in groups])
            m.pay('cover_output',n*len(groups))
        else:
            m.pay('graph_edges',n*n)
            subject = dict(weights=[1]*n,edges=[[i,j] for i in range(n)
                            for j in range(i) if rows[i]>>j & 1])
            spec = graph.ask_spec(dict(kind='independent',subject=subject,pruning='governed'))
            answer = exchange.workspace(m).request(spec,goal,m)
            if answer is None:
                raise Exhausted
            verify_graph(subject,answer,m)
            chosen = sum(1<<i for i in answer['chosen'])
            ev.update(proof='independent',question=goal.question,caps=answer['caps'])
        m.pay('selection',n)
        ev['selected'] = [x for i,x in enumerate(labels) if chosen>>i & 1]
        goal.record('checked',proof=ev['proof'],value=len(ev['selected']))
        result = dict(status='candidate',kind='computed',answer=len(ev['selected']))
    except (Exhausted,graph.Blocked,*UNSUPPORTED) as exc:
        reason = 'graph budget' if isinstance(exc,Exhausted) else str(exc)[:120]
        goal.record('fallback',reason=reason)
        result = dict(status='no_candidate',reason=reason)
    return dict(result,paid=m.paid,ledger=dict(m.count),evidence=ev)
