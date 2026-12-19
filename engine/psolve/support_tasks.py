"""V17 observed proof closure + N179/N180 scope-relative support questions.

The universe is a frozen graph of explicit checked rule instances, NOT
models or a mathematical domain. Absence of a route is never interpreted
as mathematical necessity. An exact proof task, including its context, is
the unit of avoidance. No solver or semantic evaluator.
"""
from . import base_engine as B,base_objects as O,scoped_proof as C
from .program_kernel import Invalid


def request(a,goal,graph,family):
    t=B.req(a,'support',goal,graph,a.seq(*family));parts(a,t);return t


def parts(a,t):
    goal,graph,family=O.need(t,'task/support',3)
    O.need(goal,'task/prove',2);C.validate_task(a,goal)
    edges,dropped=O.need(graph,'evidence/observed-graph',2)
    if edges.kind!='tuple' or len(set(edges.args))!=len(edges.args) or type(dropped.atom) is not int or dropped.atom<0:
        raise Invalid('support graph shape')
    if family.kind!='tuple' or len(set(family.args))!=len(family.args) or goal in family.args:
        raise Invalid('support family shape')
    for item in family.args:
        O.need(item,'task/prove',2);C.validate_task(a,item)
    return goal,graph,family


def legal_edges(a,m,graph):
    edges,_=O.need(graph,'evidence/observed-graph',2)
    for edge in edges.args:
        m.pay('support_edge_check')
        g,r,p,needs=O.need(edge,edge.op,4)
        if r.kind!='symbol' or p.kind!='tuple' or needs.kind!='tuple':raise Invalid('support edge shape')
        if edge.op=='evidence/inference':
            t=C.task(a,g);nt=tuple(C.task(a,n) for n in needs.args)
        elif edge.op=='evidence/inference-scoped':
            t=g;nt=needs.args
        else:raise Invalid('foreign support edge')
        if C.checked_premises(a,m,t,r.atom,p.args)!=nt:raise Invalid('support edge premise mismatch')
        yield t,r.atom,p.args,nt


def avoid(a,m,goal,graph,ban,legal):
    # V17 closure: explicit hyperedge reachability on observed proof tasks.
    proofs={};blocked=set(ban.args)
    while True:
        changed=False
        for t,r,p,needs in legal:
            m.pay('support_graph_step',1+len(needs))
            if t in blocked or t in proofs or any(n not in proofs for n in needs):continue
            proofs[t]=C.proof(a,t,r,p,tuple(proofs[n] for n in needs));changed=True
        if goal in proofs:
            C.replay(a,m,goal,proofs[goal])
            return a.call('evidence/task-avoidance',graph,goal,ban,a.symbol('observed-witness'),proofs[goal])
        if not changed:
            return a.call('evidence/task-avoidance',graph,goal,ban,a.symbol('observed-graph-no-route'),a.seq(*proofs))


def compute(a,m,t,cap):
    goal,graph,family=parts(a,t)
    edges,_=O.need(graph,'evidence/observed-graph',2)
    if len(edges.args)>cap or len(family.args)>cap:raise Invalid('support request cap')
    legal=tuple(legal_edges(a,m,graph))
    baseline=avoid(a,m,goal,graph,a.seq(),legal)
    singles=tuple(avoid(a,m,goal,graph,a.seq(x),legal) for x in family.args)
    collective=avoid(a,m,goal,graph,family,legal)
    # V17 mandatory disjunctive frontier is relative to the fixed graph.
    # Do not label a blocked query necessary if no baseline proof exists.
    if baseline.args[3].atom!='observed-witness':label='baseline-unresolved'
    elif collective.args[3].atom=='observed-witness':label='collectively-avoidable'
    elif all(x.args[3].atom=='observed-witness' for x in singles):label='observed-collective-frontier'
    else:label='observed-obstruction-with-individual-blocker'
    return a.call('evidence/support-profile',t,baseline,a.seq(*singles),collective,a.symbol(label))


def binding(a,t,p):
    bound,base,singles,joint,label=O.need(p,'evidence/support-profile',5)
    if bound is not t:raise Invalid('foreign support report')
    goal,graph,family=parts(a,t)
    if singles.kind!='tuple' or len(singles.args)!=len(family.args):raise Invalid('support report family')
    for row,ban in zip((base,*singles.args,joint),(a.seq(),*(a.seq(x) for x in family.args),family)):
        g,q,b,status,value=O.need(row,'evidence/task-avoidance',5)
        if g is not graph or q is not goal or b is not ban or status.atom not in ('observed-witness','observed-graph-no-route'):
            raise Invalid('support report query binding')
    if label.atom not in ('baseline-unresolved','collectively-avoidable','observed-collective-frontier','observed-obstruction-with-individual-blocker'):
        raise Invalid('unknown support profile label')
    return a.call('result/observed-support',p)


def replay(a,m,t,p,cap):
    binding(a,t,p)
    if compute(a,m,t,cap) is not p:raise Invalid('support report mismatch')
    return True
