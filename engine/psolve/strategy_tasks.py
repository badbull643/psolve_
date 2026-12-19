"""Recursive, typed B tasks over actual runtime strategy alternatives.

No strategy task is proof authority. A search recursively decomposes the
actual finite *strategy* menu (not a mathematical domain), checks each
measured trial in the same task graph, composes its evidence, and asks the
ordinary generic construction machinery to acquire/reuse a route builder.
"""
from . import base_objects as O, strategy_episode as SE, construction as GC
from . import dependent_build as DB, scoped_proof as C, operation_algebra as A
from .program_kernel import Invalid

KINDS=('task/strategy-search','task/strategy-region','task/strategy-arm')

def search(a,episode):
    SE.parts(a,episode)
    root=episode.args[0]
    anchor=root.args[0]
    C.validate_task(a,anchor)
    return a.call(KINDS[0],anchor,episode)

def parts(a,t):
    if t.op==KINDS[0]:
        anchor,episode=O.need(t,t.op,2)
        _,src,_,_=SE.parts(a,episode)
        lo,hi=0,1<<len(src.args)
    else:
        anchor,episode,left,right=O.need(t,t.op,4)
        _,src,_,_=SE.parts(a,episode)
        lo,hi=left.atom,right.atom
        if type(lo) is not int or type(hi) is not int or not 0<=lo<hi<=1<<len(src.args):
            raise Invalid('strategy region range')
        size=hi-lo
        # Canonical dyadic subregions of the actual bounded candidate menu.
        if lo%size or size&(size-1) or (t.op==KINDS[2])!=(size==1) or t.op not in KINDS[1:]:
            raise Invalid('strategy region shape')
    if anchor is not episode.args[0].args[0] or episode.args[1].args[17].op=='strategy/episode-bundle':raise Invalid('strategy anchor or recursive prefix binding')
    C.validate_task(a,anchor)
    return episode,lo,hi

def region(a,episode,lo,hi):
    return a.call(KINDS[2] if hi-lo==1 else KINDS[1],episode.args[0].args[0],episode,a.atom(lo),a.atom(hi))

def children(a,t):
    ep,lo,hi=parts(a,t)
    if t.op==KINDS[0]:return (region(a,ep,lo,hi),)
    if t.op==KINDS[2]:return ()
    mid=(lo+hi)//2
    return region(a,ep,lo,mid),region(a,ep,mid,hi)

def allowed_parent(a,parent,t):
    ep,_,_=parts(a,t)
    if parent is None:return False
    if t.op==KINDS[0]:return parent is ep.args[0]
    return parent.op in KINDS[:2] and t in children(a,parent)

def owned(q,memo):
    r=memo.get(q)
    if r is None or r.args[0] is not q:raise Invalid('missing owned strategy dependency')
    return r

def arm_value(a,t,p):
    ep,lo,hi=parts(a,t)
    if t.op!=KINDS[2]:raise Invalid('not strategy arm')
    # CP32 full selection checks all accounting and matching. An individual
    # arm additionally binds the exact route and budget; replay verifies it.
    if p.op!='evidence/strategy-episode-arm' or p.args[0] is not SE.portfolio(a,ep.args[2],lo):
        raise Invalid('foreign strategy arm')
    return a.call('result/strategy-arms',a.seq(p))

def arm_run(a,m,t,config):
    ep,lo,hi=parts(a,t)
    return SE.execute(a,m,ep,lo,config)

def region_result(a,t,memo):
    if t.op!=KINDS[1]:raise Invalid('not strategy region')
    qs=children(a,t);rows=[]
    for q in qs:
        r=owned(q,memo)
        xs,=O.need(r.args[1],'result/strategy-arms',1)
        rows.extend(xs.args)
    p=a.call('evidence/strategy-region',t,a.seq(*qs),a.seq(*rows))
    return a.call('result/strategy-arms',p.args[2]),p

def portfolio_report(a,t,memo):
    if t.op!=KINDS[0]:raise Invalid('not strategy search')
    ep,_,_=parts(a,t)
    r=owned(children(a,t)[0],memo)
    xs,=O.need(r.args[1],'result/strategy-arms',1)
    return SE.selection(a,ep,xs.args)

def synthesis(a,t,memo):
    """Ask the existing general grammar for a route-vector constructor.

    The actual selected strategy records are B inputs, not a supplied
    executable definition. Exact source constraints require the generated
    builder to preserve each position. The same generic task works on any
    B operands (including task, evidence, grammar or policy objects).
    """
    report=portfolio_report(a,t,memo)
    xs=report.args[3].args[0].args
    ty=tuple(GC.typ(a,'object') for _ in xs)
    pattern=a.call('synth/tuple',a.seq(*(a.call('synth/source',a.atom(i+1)) for i in range(len(xs)))))
    return GC.request(a,t.args[0],ty,xs,pattern)

def fresh_invocation(a,t,memo):
    report=portfolio_report(a,t,memo)
    q=synthesis(a,t,memo);r=owned(q,memo)
    d,service=O.need(r.args[1],'result/synthesis',2)
    # A distinct actual trial's route vector is a novel binding, not an
    # invented mathematical example or reuse of the previous output.
    other=report.args[1].args[1 if report.args[2].atom==0 else 0].args[0]
    xs=other.args[0].args
    fresh=GC.request(a,q.args[0],q.args[1].args,xs,q.args[3])
    return GC.invocation(a,fresh,d),other.args[0]

def transfer_invocation(a,t,memo):
    # A genuinely different B-role binding from the frozen engine state:
    # scheduler strategy and exact pending/checked policy task identity.
    # No new rule, program literal, mathematical example or old output.
    ep,_,_=parts(a,t);q=synthesis(a,t,memo);r=owned(q,memo)
    d=O.need(r.args[1],'result/synthesis',2)[0]
    snap,src,_,_=SE.parts(a,ep)
    inputs=(snap.args[5].args[4],src.args[0].args[1])[:len(q.args[2].args)]
    fresh=GC.request(a,q.args[0],q.args[1].args,inputs,q.args[3])
    return GC.invocation(a,fresh,d),a.seq(*inputs)

def composition_demand(a,t,memo):
    # The strategy definition is itself an input to another ordinary
    # synthesis task. Ask for a checked structural composition with the
    # existing one-node count observation, not a supplied composite body.
    q=synthesis(a,t,memo);d=O.need(owned(q,memo).args[1],'result/synthesis',2)[0]
    observer=A.core(a,'count').args[3]
    pattern=a.call('synth/observes',a.symbol('compose'),a.seq(a.call('synth/source',a.atom(1)),a.call('synth/source',a.atom(2))))
    return GC.request(a,t.args[0],(GC.typ(a,'service'),GC.typ(a,'service')),(d,observer),pattern)

def composed_invocation(a,t,memo):
    q=composition_demand(a,t,memo);r=owned(q,memo)
    _,receipt=O.need(r.args[1],'result/synthesis',2);DB.checked(receipt,memo)
    observation,=O.need(receipt.args[1],'result/checked-service',1)
    composite=A.checked_observation(a,observation,'compose',memo)
    selected=portfolio_report(a,t,memo).args[3].args[0]
    anchor=t.args[0]
    return DB.service_task(a,anchor,composite,(anchor,anchor,*selected.args)),selected

def next_request(a,t,rows,memo):
    if t.op==KINDS[1]:
        qs=children(a,t)
    elif t.op==KINDS[0]:
        qs=children(a,t)
        if rows:qs+= (synthesis(a,t,memo),)
        if len(rows)>=2:qs+=(fresh_invocation(a,t,memo)[0],)
        if len(rows)>=3:qs+=(transfer_invocation(a,t,memo)[0],)
        if len(rows)>=4:qs+=(composition_demand(a,t,memo),)
        if len(rows)>=5:qs+=(composed_invocation(a,t,memo)[0],)
    else:raise Invalid('strategy arm has no child')
    if len(rows)>len(qs):raise Invalid('strategy continuation cursor')
    for q,r in zip(qs,rows):
        if owned(q,memo) is not r:raise Invalid('strategy continuation receipt')
    return qs[len(rows)] if len(rows)<len(qs) else None

def search_result(a,t,memo):
    report=portfolio_report(a,t,memo)
    synth=synthesis(a,t,memo);r=owned(synth,memo)
    definition,service=O.need(r.args[1],'result/synthesis',2)
    DB.checked(service,memo)
    selected,=O.need(service.args[1],'result/checked-service',1)
    if report.args[3] is not a.call('strategy/path-portfolio',selected):
        raise Invalid('synthesized route differs')
    fresh,expected=fresh_invocation(a,t,memo)
    r2=owned(fresh,memo);value,=O.need(r2.args[1],'result/checked-service',1)
    if value is not expected or fresh.args[1] is not definition:
        raise Invalid('strategy builder fresh binding differs')
    transfer,expected=transfer_invocation(a,t,memo);r3=owned(transfer,memo)
    value,=O.need(r3.args[1],'result/checked-service',1)
    if value is not expected or transfer.args[1] is not definition:
        raise Invalid('strategy builder heterogeneous binding differs')
    compose=composition_demand(a,t,memo);inv,selected=composed_invocation(a,t,memo)
    r4=owned(inv,memo);observation,=O.need(r4.args[1],'result/checked-service',1)
    count=A.checked_observation(a,observation,'count',memo)
    if observation.args[1].args!=(selected,) or count is not a.atom(len(selected.args)):
        raise Invalid('composed strategy observation differs')
    p=a.call('evidence/strategy-search',t,children(a,t)[0],synth,fresh,report,definition,transfer,compose,inv)
    return a.call('result/strategy-search',report.args[3],definition),p

def binding(a,t,p,memo,config,verify=False):
    if t.op==KINDS[2]:
        if verify and arm_run(a,a.m if a.m is not None else SE.ReplayOuter(),t,config) is not p:
            raise Invalid('strategy arm replay differs')
        return arm_value(a,t,p)
    v,expected=region_result(a,t,memo) if t.op==KINDS[1] else search_result(a,t,memo)
    if expected is not p:raise Invalid('strategy evidence differs')
    return v
