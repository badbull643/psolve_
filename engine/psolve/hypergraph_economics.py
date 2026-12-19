"""CP59: purchased typed closure stages with an exact local trial ledger.

No supplied winning construction. Whole consumed programs are the cheapest
first purchase, shallow generic closure is next, unrestricted CP58 closure
last. Every stage, numeric alias and refusal is a replayable observation.
The optional within-root controller uses actual prior direct proof work and
checked numeric witness aliases; suppression is bounded search, not proof of
nonexistence. No source numerical target value is copied.
"""
from fractions import Fraction
from . import base_objects as O,scoped_proof as C,proof_rules as Q
from . import hypergraph_programs as GP,hypergraph_composition as GC,hypergraph_runtime as H
from .program_kernel import Invalid

LIMITS=(48,96,192)
COMPOSE_LIMITS=(48,64,96,192)
PARAMETER_LIMITS=(48,64,64,96,192)
MAX_STEPS=4096
MAX_HISTORY=336
WINDOW=8
NORMAL_CAP=16

def source_rows(a,m,cat):
    """Read already checked consumed program quotes, do not re-run source
    subtrees. Prices are stored direct measurement work, not full costs.
    """
    from . import construction_learning as CL,occurrence_interfaces as OI
    _,entries=CL.catalogue_parts(cat);rows={}
    for e in entries:
        m.pay('ec_source_scan')
        if e.op!='definition/choice-origin-occurrence':continue
        receipt=e.args[3].args[1];f=receipt.args[1]
        if len(f.args)!=11:continue
        quotes={r.args[0]:r.args[2].atom for r in f.args[9].args[2].args}
        for p in OI.leaves(a,receipt.args[3].args[0]):
            m.pay('ec_source_leaf')
            if p.op!='choice/hyper-program':continue
            if p not in quotes:raise Invalid('ec missing checked source price')
            origins,price=rows.setdefault(p,([],0))
            if e in origins:continue
            origins.append(e);rows[p]=(origins,price+quotes[p])
    return tuple(a.call('ec/source',p,a.seq(*es),a.atom(price)) for p,(es,price) in sorted(rows.items(),key=lambda x:(Fraction(x[1][1],len(x[1][0])),-len(x[1][0]))))

def measurements(a,m,hg,cat,stage,acquired=()):
    if stage:
        return GC.synthesize(a,m,hg,cat,False,stage,acquired)
    run,receipt=GC.measured_runner(a,m,hg);out=[];selected=[];failed=0;quote=0;seen=set()
    from . import hypergraph_capabilities as HC
    codes=[src.args[0] for src in source_rows(a,m,cat)]
    codes.extend(GP.wrap(a,HC.invocation(a,x)) for x in acquired if x.args[0].args[2].atom=='numeric')
    for code in codes:
        p=code.args[0]
        if p in seen:continue
        seen.add(p);r,price=run(p);quote+=price
        if r is None:failed+=1;continue
        try:rec=receipt(p)
        except Invalid:failed+=1;continue
        def support(v):
            m.pay('ec_source_support')
            if v.args[1].kind=='tuple':return frozenset(v.args[1].args)
            return frozenset().union(*(support(x) for x in v.args[2].args))
        out.append(rec);selected.append(a.call('gc/selected',code,a.atom(len(out)-1),a.atom(price),a.atom(len(support(r)))))
        if len(out)>=GP.MAX_PROGRAMS:break
    stats=tuple(a.call('gc/stat',a.symbol(k),a.atom(v)) for k,v in (('set_trials',0),('scalar_trials',len(seen)),('failed_trials',failed),('evaluation_quote',quote),('duplicate_results',0),('pair_trials',0),('owned_bindings',len(out))))
    return tuple(out),a.call('gc/closure',a.seq(),a.seq(*stats),a.seq(*selected),a.atom(False))

def stage_space(a,m,t,cat,stage,feedback,capabilities=False,capability_composition=False,parameterized=False,proof_composition=False,views=False,view_learning=False):
    from . import occurrence_interfaces as OI
    if stage==-1:
        if not views or not proof_composition:raise Invalid('view mode')
        from . import structural_views as SV
        return SV.space(a,m,t,cat,view_learning,feedback)
    limits=PARAMETER_LIMITS if parameterized else COMPOSE_LIMITS if capability_composition else LIMITS
    if type(stage) is not int or not 0<=stage<len(limits):raise Invalid('ec stage bound')
    if stage==0 and not source_rows(a,m,cat):return None
    try:f=GP.frontier(a,m,t,True,cat,False,True,False,True,stage,feedback,capabilities,capability_composition,parameterized,proof_composition)
    except Invalid:return None
    if not f.args[6].args:return None
    return OI.plan_space(a,m,t,cat,f,True,limits[stage])

def open_space(a,m,t,cat,feedback,capabilities=False,capability_composition=False,parameterized=False,proof_composition=False,views=False,view_learning=False):
    for phase in range(-1 if views else 0,len(PARAMETER_LIMITS if parameterized else COMPOSE_LIMITS if capability_composition else LIMITS)):
        sp=stage_space(a,m,t,cat,phase,feedback,capabilities,capability_composition,parameterized,proof_composition,views,view_learning)
        if sp is not None:return a.call('ec/space',t,cat,a.atom(feedback),sp,*((a.atom(True),) if capabilities else ()),*((a.atom(True),) if capability_composition else ()),*((a.atom(True),) if parameterized else ()),*((a.atom(True),) if proof_composition else ()),*((a.atom(True),a.atom(view_learning)) if views else ()))
    return None

def state(a,seed,sp,remaining,active,history,normal,quote,n):
    return a.call('worklet/economic-search',seed,sp,remaining if getattr(remaining,'kind',None)=='tuple' else a.seq(*remaining),active,history if getattr(history,'kind',None)=='tuple' else a.seq(*history),normal,a.atom(quote),a.atom(n))

def initial(a,seed):
    sp=seed.args[3];none=a.atom(None)
    return state(a,seed,sp,sp.args[2].args,none,(),none,0,0)

def normalize(a,m,w):
    """Only explicit closed numeric constructor reductions via kernel.
    Return a trace; not a proof or decision on the original claim."""
    cur=w;trace=[]
    for _ in range(NORMAL_CAP):
        m.pay('ec_normal_scan')
        if cur.op=='term/const':
            if not C.numeric_syntax(a,m,cur):raise Invalid('ec normal type')
            return a.call('ec/normal',w,cur,a.seq(*trace))
        site=None
        for path,n in Q.sites(cur):
            m.pay('ec_normal_site')
            if n.op!='term/const' and n.args and all(x.op=='term/const' for x in n.args):
                site=path;break
        if site is None:raise Invalid('ec no closed numeric site')
        pl,needs=Q.local_prepare(a,m,cur,a.symbol('elementary-replace'),a.datum(site)).args
        if len(needs.args)!=1:raise Invalid('ec local normalization arity')
        nxt=needs.args[0];trace.append(a.call('ec/reduction',cur,pl,nxt));cur=nxt
    raise Invalid('ec normal bound')

def family(m,recipe):
    # Read the already admitted typed recipe, not a new B constructor.
    code=recipe.args[0]
    if code.op=='choice/pcall':code=code.args[2]
    h=code.args[1].args[0].args[0].atom if code.op=='choice/make' else code.op
    count=0;todo=[code]
    while todo:
        x=todo.pop();m.pay('ec_family_visit')
        if x.op=='choice/make':todo.extend(x.args[1].args[1:])
        else:count+=1
    return h,count

def size(m,w):
    z=0;todo=[w]
    while todo:
        n=todo.pop();m.pay('ec_size');z+=1
        if n.op!='term/const':todo.extend(n.args)
    return z

def pick(a,m,remaining,history,feedback):
    if not feedback:return remaining[0],a.atom(0)
    prices={}
    for rec in history[-32:]:
        m.pay('ec_policy_observation')
        r,_,outcome,quote,_=rec.args
        if outcome.atom!='refused':continue
        k=family(m,r);p,n=prices.get(k,(0,0));prices[k]=(p+quote.atom,n+1)
    # Unseen construction family earns one opportunity. Windowed ranking
    # prevents unbounded displacement; all decisions are observations.
    best=None
    for i,r in enumerate(remaining[:WINDOW]):
        m.pay('ec_policy_rank')
        price,n=prices.get(family(m,r),(0,0));key=(Fraction(price,n) if n else Fraction(0),i)
        if best is None or key<best[0]:best=(key,r)
    return best[1],a.atom(best[0][0])

class Quote:
    def __init__(self,m):self.m=m;self.paid=0
    def pay(self,k,n=1):
        self.m.pay(k,n)
        if k.startswith('hyper_') or k in ('local_rule_check','elementary_step','proof_replay_step'):self.paid+=n

def advance(a,m,s):
    seed,sp,todo,active,past,normal,q,step=O.need(s,'worklet/economic-search',8)
    t,cat,feedback,_=seed.args[:4];feedback=feedback.atom;capabilities=len(seed.args)>=5;capability_composition=len(seed.args)>=6;parameterized=len(seed.args)>=7;proof_composition=len(seed.args)>=8;views=len(seed.args)==10;view_learning=views and seed.args[9].atom
    phase=sp.args[1].args[10].args[0].atom
    n=step.atom+1;none=a.atom(None);remain=todo.args;history=past.args
    if n>MAX_STEPS:return 'exhausted',s,none
    def out(k,obs,ns=sp,rs=todo,act=active,hs=past,no=normal,price=q.atom):
        return k,state(a,seed,ns,rs,act,hs,no,price,n),obs
    if active is none:
        if not remain:
            for j in range(phase+1,len(PARAMETER_LIMITS if parameterized else COMPOSE_LIMITS if capability_composition else LIMITS)):
                ns=stage_space(a,m,t,cat,j,feedback,capabilities,capability_composition,parameterized,proof_composition,views,view_learning)
                if ns is not None:
                    return out('active',a.call('ec/widen',a.atom(phase),a.atom(j),ns,a.atom(len(history))),ns=ns,rs=ns.args[2].args,no=none,price=0)
            return 'exhausted',s,none
        recipe,estimate=pick(a,m,remain,history,feedback)
        rs=tuple(x for x in remain if x is not recipe)
        no=none
        if phase==-1 or feedback or (proof_composition and recipe.args[0].op=='choice/pcall'):
            try:no=normalize(a,m,recipe.args[1])
            except Invalid:
                return out('refused',a.call('ec/normal-refused',recipe),rs=rs,no=none,price=0)
            value=no.args[1];sz=size(m,recipe.args[1])
            for prior in reversed(history):
                m.pay('ec_alias_lookup')
                if prior.args[1] is value and prior.args[2].atom=='refused' and prior.args[4].atom<=sz:
                    return out('refused',a.call('ec/alias',recipe,no,prior),rs=rs,no=none,price=0)
        inner=H.initial(a,a.call('occurrence/space',t,sp.args[1],a.seq(recipe)))
        return out('active',a.call('ec/launch',recipe,no,estimate,a.atom(phase)),rs=rs,act=inner,no=no,price=0)
    meter=Quote(m);old=a.m;a.m=meter
    try:k,inner,obs=H.advance(a,meter,active)
    finally:a.m=old
    price=q.atom+meter.paid
    if k=='active':return out('active',obs,act=inner,price=price)
    if k not in ('checked','refused'):raise Invalid('ec inner terminal')
    recipe=active.args[0].args[2].args[0]
    record=a.call('ec/trial',recipe,normal.args[1] if normal is not none else none,a.symbol(k),a.atom(price),a.atom(size(m,recipe.args[1])))
    if k=='checked':return 'checked',inner,a.call('ec/winner',obs,record)
    hs=(*history,record)[-MAX_HISTORY:]
    return out('refused',a.call('ec/refused',obs,record),act=none,hs=hs,price=0,no=none)

def validate(a,m,seed,s):
    if s.op!='worklet/economic-search' or s.args[0] is not seed or len(s.args)!=8 or type(s.args[-1].atom) is not int or not 0<=s.args[-1].atom<=MAX_STEPS:
        raise Invalid('ec checkpoint bound')
    cur=initial(a,seed)
    for _ in range(s.args[-1].atom):
        k,cur,_=advance(a,m,cur)
        if k not in ('active','refused'):raise Invalid('ec checkpoint past terminal')
    if cur is not s:raise Invalid('ec checkpoint changed prefix')
