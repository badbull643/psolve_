"""Failure-driven typed construction over exact observed proof debts.

A support/cut profile is about the recorded graph, not all proofs or all
mathematical values. Only live, same-scope proof receipts can serve as lifts.
The generated service proposes a request; the common runtime must still
prove it. The incumbent plan remains a legal fallback.
"""
from . import base_objects as O, scoped_proof as C, information_tasks as I
from . import representation_tasks as RP, construction as GC, dependent_build as DB
from .program_kernel import Invalid

MAX_LIFTS=4
MAX_COST_NODES=64

def structural_cost(m,proof):
    """Capped exact B-DAG footprint, not a claimed execution-time estimate."""
    seen=set();todo=[proof]
    while todo and len(seen)<MAX_COST_NODES:
        x=todo.pop();m.pay('reasoning_proof_cost_visit')
        if x in seen:continue
        seen.add(x);m.pay('reasoning_proof_cost_edges',len(x.children));todo.extend(x.children)
    return len(seen)


def assessments(a,m,info,leaf,memo):
    """Exact exclusions for individual bindings, never a family theorem.

    A mismatched context, equal goal, or already-present premise violates
    the checked-return contract. A constant lift is merely deferred by
    this experiment, not certified useless. No failed proof is evidence.
    """
    q,p=info.args[0],info.args[2]
    if memo.get(q) is not info or info.args[1] is not I.binding(a,q,p):
        raise Invalid('foreign structural information receipt')
    if leaf not in p.args[1].args:raise Invalid('foreign structural debt')
    g,c=C.goal_context(a,leaf);given,_=C.parts(a,c);rows=[]
    for source in q.args[3].args:
        m.pay('reasoning_source_candidate')
        lift,raw,_=DB.checked(source,memo);h,d=C.goal_context(a,lift)
        if raw is not C.result_value(a,lift):raise Invalid('foreign structural lift')
        rank=-1;cost=-1
        if d is not c:status='contract-different-scope'
        elif h is g:status='contract-identical-goal'
        elif h in given:status='contract-premise-present'
        elif h.op=='term/const':status='heuristic-deferred-constant'
        else:
            linked=any(x.args[0] is source and leaf in x.args[1:3] for x in p.args[4].args)
            rank=0 if linked else 1 if h.op==g.op else 2
            status='eligible-binding';cost=structural_cost(m,source.args[2])
        rows.append(a.call('reasoning/lift-assessment',leaf,source,a.symbol(status),a.atom(rank),a.atom(cost)))
    return a.seq(*rows)


def demand(a,m,info,rep,plan,k,memo):
    """Select a bounded actual question, not a supplied program or answer."""
    q,p=info.args[0],info.args[2]
    if memo.get(q) is not info or info.args[1] is not I.binding(a,q,p):
        raise Invalid('foreign structural information receipt')
    if rep is a.atom(None):return None
    rp=RP.task(a,info)
    if memo.get(rp) is not rep or rep.args[1] is not RP.binding(a,rp,rep.args[2]):
        raise Invalid('foreign structural representation receipt')
    support,reqs=O.need(plan,'information/plan',2)
    leaf=support.args[k];direct=reqs.args[k]
    if direct.op!='task/return' or not any(leaf in cut.args for cut in p.args[2].args[0].args[3].args):
        return None
    if RP.question_for(m,rep,leaf) is None:return None
    # One probe per alternative support. Scope and linked representation
    # evidence decide which *actual* receipts are useful, rather than an
    # operation code or a mathematical value. Preserve tied alternatives.
    if any(x.op=='task/return' for x in reqs.args[:k]):return None
    ranked=[(rank.atom,cost.atom,source) for _,source,status,rank,cost in
            (row.args for row in assessments(a,m,info,leaf,memo).args)
            if status.atom=='eligible-binding']
    ranked.sort(key=lambda x:(x[0],x[1]))
    if len(ranked)<2 and not any(rank==0 for rank,_,_ in ranked):return None
    sources=tuple(r for _,_,r in ranked[:MAX_LIFTS])
    if not sources:return None
    return GC.request(a,leaf,(GC.typ(a,'receipt'),)*len(sources),sources,a.call('synth/return-for'))

def chosen(a,d,record,memo):
    """Replay checked synthesis and check the exact leaf/lift binding."""
    # The task runtime already independently replayed the certificate on
    # installation (and on checkpoint restore). Do not repeat the whole
    # syntax search just to consume that exact owned result.
    bound,value,proof=DB.checked(record,memo)
    if bound is not d:raise Invalid('foreign debt construction receipt')
    definition,service=O.need(value,'result/synthesis',2)
    source,_,_=DB.checked(service,memo)
    t,_,r=O.need(proof,'evidence/synthesis',3)
    if t is not d or r is not service or source is not GC.invocation(a,d,definition):
        raise Invalid('foreign debt construction service')
    raw,=O.need(service.args[1],'result/checked-service',1)
    GC.matches(a,d,raw,memo)
    return raw

def requests(a,m,info,rep,plan,rows,memo,enabled):
    """Verify completed prefix and use the exact independently proved requests."""
    support,original=plan.args;actual=list(original.args)
    if len(rows)>len(actual):raise Invalid('information cursor')
    for k,row in enumerate(rows):
        request,_,_=O.need(row,'task/result',3)
        if request is not actual[k]:
            d=demand(a,m,info,rep,plan,k,memo) if enabled else None
            if d is None or d not in memo or chosen(a,d,memo[d],memo) is not request:
                raise Invalid('foreign constructed information debt')
        I.record_proof(a,m,support.args[k],request,row,memo);actual[k]=request
    return a.call('information/plan',support,a.seq(*actual))
