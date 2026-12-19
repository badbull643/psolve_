"""CP50: resumable checked hypothesis programs and evidence-based ordering.

Only an admitted CP49 plan can provide the projected constructor and source
control names. A finite B program expresses two dependent proof requests;
each local request, checked leaf and checked return is a safe worklet slice.
Refusal records bind the exact failing request/phase and replayable prefix.
No source numerical conclusion is accepted as a new fact. Original root
replay remains decisive. The binary single-hole CP49 interface and unary
local rule graph remain supplied restrictions.
"""
from . import base_objects as O, scoped_proof as C, proof_rules as Q
from . import induced_interfaces as IF, construction_learning as CL
from .program_kernel import Invalid

MAX_SLICES=64
MAX_QUOTE=32768


class Count:
    """Count actual deterministic B and kernel work, delegating every charge."""
    def __init__(self,m):self.m=m;self.paid=0
    def pay(self,k,n=1):
        self.m.pay(k,n);self.paid+=n


def measured(a,m,fn,*args):
    meter=Count(m);old=a.m;a.m=meter
    try:return fn(a,meter,*args),meter.paid
    finally:a.m=old


def feature(row):
    # Local head/arity, candidate constructor, operand register. No numeric
    # values or mathematical meaning, no equality orientation assumption.
    _,pc,h,pos,_,known=row.args
    return (*pc.args[:2],h,pos)


def unknowns(plan):return tuple(x for x in plan.args[5].args if not x.args[5].atom)


def observations(a,m,t,cat,plans):
    contracts=set(p.args[4] for p in plans.args);out=[]
    for c,fs in IF.owned(cat).items():
        if c not in contracts:continue
        for f in fs:
            if f.args[0].args[2].args[0] is t.args[0]:continue
            m.pay('hypothesis_positive_observation')
            out.append(a.call('hypothesis/positive',c,*f.args[3].args[:2],*f.args[4:6],f))
    return a.seq(*out)


def support(policy,plan,row):
    return tuple(x.args[-1] for x in policy.args[1].args if x.args[:5]==(plan.args[4],*feature(row)))


def pick(a,m,plans,policy,refusals):
    denied=set();negative={}
    for row in refusals.args:
        refusal,price=O.need(row,'hypothesis/refusal-record',2)
        plan,_,_,_=O.need(refusal,'hypothesis/refusal',4);denied.add(plan)
        for r in unknowns(plan):
            key=(plan.args[4],*feature(r));negative[key]=negative.get(key,0)+1
    ranked=[]
    for i,p in enumerate(plans.args):
        m.pay('hypothesis_rank_candidate')
        if p in denied:continue
        missing=unknowns(p)
        if policy.args[0].atom:
            pos=sum(len(support(policy,p,row)) for row in missing)
            neg=sum(negative.get((p.args[4],*feature(row)),0) for row in missing)
            # Completely matched plans first. Exact observed local feature
            # support ranks competing hypotheses; observed refusals decrease
            # priority, never eliminate other hypotheses as false theorems.
            rank=(bool(missing),-(pos-neg),-pos,i)
        else:rank=(i,)
        ranked.append((rank,p))
    return min(ranked,key=lambda x:x[0])[1] if ranked else None


def rehearse_source(a,m,e):
    p=e.args[2];use=e.args[3]
    if e.op=='definition/choice-origin-single':return CL.single_origin(a,m,p,use)
    if e.op=='definition/choice-origin-induced':
        from . import durable_fragments as DF
        ic,_=O.need(use,'induction/use',2);ex,es=CL.catalogue_parts(ic)
        return CL.induced_origin(a,m,p,use,ex,es,DF.catalogue_bundles(ic))
    raise Invalid('unsupported hypothesis quote source')


def policy(a,m,t,cat,plans,learn):
    pos=observations(a,m,t,cat,plans) if learn else a.seq()
    provisional=a.call('definition/hypothesis-search',a.atom(learn),pos,a.seq(),a.atom(0))
    if not learn:
        credit=IF.PROBE_CREDIT if any(unknowns(p) for p in plans.args) else 0
        return a.call(provisional.op,*provisional.args[:3],a.atom(credit))
    first=pick(a,m,plans,provisional,a.seq())
    if first is None:return provisional
    # Quote actual paid verification of source admissions supporting the
    # first ranked executable. Two root premise branches per local call.
    # The multiplier and maximum are supplied resource policy, not learned
    # mathematics; the measured source price is not a guarantee of cost.
    prices={};rows=[];credit=0
    for call in first.args[5].args:
        if call.args[5].atom:f=call.args[4]
        else:
            choices=support(provisional,first,call)
            if not choices:continue
            f=choices[0]
        origin=f.args[0]
        if origin not in prices:
            actual,n=measured(a,m,rehearse_source,origin)
            if actual is not origin:raise Invalid('hypothesis quote source rehearsal')
            prices[origin]=n;rows.append(a.call('hypothesis/source-price',origin,a.atom(n)))
        credit+=2*prices[origin]
    return a.call(provisional.op,a.atom(True),pos,a.seq(*rows),a.atom(min(MAX_QUOTE,credit)))


def graph(a,m,t,cat,plan):
    IF.checked_plan(a,m,t,cat,plan)
    _,base,code,w,contract,rows,hp,rprog=O.need(plan,'induction/plan',8)
    rule,head,arity,ty,mhead,mp,ml,rr,bl=contract.args
    hole=a.value(hp);member_path=a.value(mp)
    needs=C.checked_premises(a,m,t,rule.atom,(w,))
    if len(needs)!=2 or needs[0].args[0].children[0] is not mhead or Q.at(needs[0].args[0],member_path) is not w or Q.at(needs[1].args[0],hole) is not w:
        raise Invalid('induction actual embedding')
    locations=[];wp=()
    for row in reversed(rows.args):
        path,pc,h,pos,f,known=O.need(row,'induction/local-call',6)
        locations.append((a.value(path),wp,f));wp=(*wp,pos.atom)
    locations.reverse()
    mem=[(f.args[6],(*member_path,*wp)) for _,wp,f in locations]
    body=[(f.args[7],(*hole,*wp)) for _,wp,f in locations]
    body.extend((f.args[8],path) for path,_,f in reversed(locations))
    end=locations[0][2];body.append((end.args[10],()))
    def route(t,seq,leaf):
        return a.call('hypothesis/route',t,a.seq(*(a.call('hypothesis/site',source,a.datum(path)) for source,path in seq)),leaf)
    return a.call('definition/hypothesis-dependencies',t,rule,a.seq(w),a.seq(route(needs[0],mem,end.args[9]),route(needs[1],body,end.args[11])))


def frame(a,plan,g,done,q,stack,returns,cursor,steps):
    return a.call('hypothesis/frame',plan,g,a.seq(*done),q,a.seq(*stack),a.seq(*returns),a.atom(cursor),a.atom(steps))


def refusal(a,plan,state,request,reason):
    return a.call('hypothesis/refusal',plan,state,request,a.atom(reason))


def begin(a,m,t,cat,plan):
    try:g=graph(a,m,t,cat,plan)
    except Invalid as exc:return 'refused',refusal(a,plan,a.atom(None),a.call('hypothesis/prepare',t,plan),str(exc)),a.atom(None)
    return 'active',frame(a,plan,g,(),g.args[3].args[0].args[0],(),(),0,0),g


def advance(a,m,state):
    plan,g,done,q,stack,returns,cursor,steps=O.need(state,'hypothesis/frame',8)
    t,rule,payload,routes=O.need(g,'definition/hypothesis-dependencies',4)
    if not 0<=steps.atom<MAX_SLICES:raise Invalid('hypothesis slice cap')
    n=len(done.args)
    def next_frame(q0,stack0,returns0,cursor0,done0=done.args):
        return frame(a,plan,g,done0,q0,stack0,returns0,cursor0,steps.atom+1)
    # Each branch can request and return separately; the two exact original
    # premise registers are bound at the final root check.
    if n==len(routes.args):
        request=a.call('hypothesis/root-check',t,rule,payload,done)
        try:
            proofs=tuple(r.args[-1].args[2] for r in done.args)
            p=C.proof(a,t,rule.atom,payload.args,proofs);C.replay(a,m,t,p)
        except Invalid as exc:return 'refused',refusal(a,plan,state,request,str(exc)),request
        receipt=a.call('induction/execution',plan,done,p)
        return 'checked',receipt,a.call('hypothesis/root-return',request,receipt)
    route=routes.args[n];initial,sites,leaf=O.need(route,'hypothesis/route',3)
    i=cursor.atom
    if not returns.args:
        if i<len(sites.args):
            site=sites.args[i];source,path=O.need(site,'hypothesis/site',2)
            sr=O.need(source,'proof/step',4)[1]
            request=a.call('hypothesis/local-request',q,site)
            try:
                m.pay('transfer_instruction')
                goal,scope=C.goal_context(a,q)
                if scope is not C.empty(a):raise Invalid('transfer scope')
                pl,local=Q.local_prepare(a,m,goal,sr,path).args
                needs=C.checked_premises(a,m,q,sr.atom,pl.args)
                if len(needs)!=1 or needs[0] is not C.task(a,local.args[0],scope):raise Invalid('transfer checked request')
            except Invalid as exc:return 'refused',refusal(a,plan,state,request,str(exc)),request
            edge=a.call('hypothesis/checked-edge',request,sr,pl,needs[0])
            return 'active',next_frame(needs[0],(*stack.args,edge),(),i+1),edge
        request=a.call('hypothesis/leaf-request',q,leaf)
        try:
            _,sr,pl,children=O.need(leaf,'proof/step',4)
            if pl.args or children.args or C.checked_premises(a,m,q,sr.atom,()):raise Invalid('transfer open final premise')
            p=C.proof(a,q,sr.atom,(),())
        except Invalid as exc:return 'refused',refusal(a,plan,state,request,str(exc)),request
        result=a.call('task/result',q,C.result_value(a,q),p)
        return 'active',next_frame(q,stack.args,(result,),i),a.call('hypothesis/checked-return',request,result)
    if stack.args:
        edge=stack.args[-1];req,sr,pl,need=O.need(edge,'hypothesis/checked-edge',4)
        parent=req.args[0];child=returns.args[-1]
        request=a.call('hypothesis/return-request',edge,child)
        try:
            if child.args[0] is not need or C.checked_premises(a,m,parent,sr.atom,pl.args)!=(need,):raise Invalid('hypothesis return binding')
            p=C.proof(a,parent,sr.atom,pl.args,(child.args[2],))
        except Invalid as exc:return 'refused',refusal(a,plan,state,request,str(exc)),request
        result=a.call('task/result',parent,C.result_value(a,parent),p)
        return 'active',next_frame(parent,stack.args[:-1],(*returns.args,result),i),a.call('hypothesis/checked-return',request,result)
    if q is not initial or i!=len(sites.args) or returns.args[-1].args[0] is not initial:raise Invalid('hypothesis branch binding')
    request=a.call('hypothesis/branch-return',route,returns)
    complete=(*done.args,returns);next_q=routes.args[n+1].args[0] if n+1<len(routes.args) else t
    return 'active',next_frame(next_q,(),(),0,complete),request


def state(a,plans,policy,refusals,active,spent):
    return a.call('worklet/hypothesis-program',plans,policy,refusals,active or a.atom(None),a.atom(spent))


def initial(a,m,t,cat,plans,learn):
    return state(a,plans,policy(a,m,t,cat,plans,learn),a.seq(),None,0)


def validate(a,m,t,cat,plans,wire,learn):
    ps,pol,failed,active,spent=O.need(wire,'worklet/hypothesis-program',5)
    if ps is not plans or not ps.args or failed.kind!='tuple' or len(failed.args)>len(ps.args) or type(spent.atom) is not int or spent.atom<0:
        raise Invalid('hypothesis checkpoint state')
    if policy(a,m,t,cat,plans,learn) is not pol:raise Invalid('hypothesis checkpoint policy')
    past=a.seq()
    for row in failed.args:
        bad,cost=O.need(row,'hypothesis/refusal-record',2)
        O.need(bad,'hypothesis/refusal',4)
        plan=pick(a,m,ps,pol,past)
        if plan is None or bad.args[0] is not plan:raise Invalid('hypothesis checkpoint refusal order')
        (status,x,_),price=measured(a,m,begin,t,cat,plan)
        for _ in range(MAX_SLICES):
            if status!='active':break
            (status,x,_),n=measured(a,m,advance,x);price+=n
        if status!='refused' or x is not bad or cost is not a.atom(price):raise Invalid('hypothesis checkpoint refusal')
        past=a.seq(*past.args,row)
    if active is a.atom(None):
        if spent.atom:raise Invalid('hypothesis checkpoint orphan price')
    else:
        O.need(active,'hypothesis/frame',8)
        plan=pick(a,m,ps,pol,past)
        if plan is None or active.args[0] is not plan:raise Invalid('hypothesis checkpoint active plan')
        count=active.args[7].atom
        if type(count) is not int or not 0<=count<MAX_SLICES:raise Invalid('hypothesis checkpoint cursor')
        (status,x,_),price=measured(a,m,begin,t,cat,plan)
        for _ in range(count):
            if status!='active':raise Invalid('hypothesis checkpoint completed prefix')
            (status,x,_),n=measured(a,m,advance,x);price+=n
        if status!='active' or x is not active or price!=spent.atom:raise Invalid('hypothesis checkpoint prefix')
    return wire
