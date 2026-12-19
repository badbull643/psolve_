"""V132/N182 matched marginal value of acquired B program portfolios.

Compare only actual ready learned demand, from a common immutable prefix.
No mathematical evaluation, new proof rule, or externally selected lemma.
The bounded experiment measures conditional prefix value, not global utility.
"""
from . import base_objects as O,base_engine as B,learned_dispatch as V,scoped_proof as C
from . import meta_policy as M
from .program_kernel import Invalid
from .residual_unified import Stop
from .structural_runtime import RuntimeArena

HORIZON=24
MIN_TRIAL=4000
MAX_TRIAL=40000
LEASE=24

def request(a,root,snap,key,entries,quota):
    t=B.req(a,'portfolio',root,snap,key,a.seq(*entries),a.atom(HORIZON),a.atom(quota))
    parts(a,t);return t

def parts(a,t):
    root,snap,key,offers,horizon,quota=O.need(t,'task/portfolio',6)
    fields=O.need(snap,'search/v212-fusion-snapshot',18)
    if fields[2] is not root or horizon.atom!=HORIZON or type(quota.atom) is not int or not MIN_TRIAL<=quota.atom<=MAX_TRIAL:
        raise Invalid('portfolio prefix or bounds')
    attempted,job,*_=O.need(fields[16],'meta/state',6)
    if attempted.atom is not True or job is not a.atom(None):raise Invalid('recursive portfolio prefix')
    _,jobs,_,_,policy,_,_=M.agenda_parts(fields[5])
    a.pay('portfolio_binding_scan',1+len(jobs.args))
    rows=[r for r in jobs.args if r.args[0] is key]
    if len(rows)!=1:raise Invalid('foreign portfolio demand')
    kind_bias,credit=M.policy_parts(a,policy)
    ready=[]
    for row in jobs.args:
        k,_,lane,kind,_,telemetry,_=O.need(row,'worklet/state',7)
        priority,_,ticket,status=a.value(telemetry)
        if status=='ready' and lane.atom!='meta':ready.append((max(0,priority-credit) if kind.atom==kind_bias else priority,ticket,k))
    if not ready or (M.reserved_return(fields[5]) or min(ready,key=lambda r:r[:2])[2]) is not key:raise Invalid('foreign portfolio ready order')
    _,demand,lane,kind,state,telemetry,_=O.need(rows[0],'worklet/state',7)
    goal,context=O.need(demand,'task/prove',2)
    if lane.atom!='learned' or kind.atom!='producer' or a.value(telemetry)[3]!='ready' or context is not C.empty(a):
        raise Invalid('inactive portfolio demand')
    plans,i=O.need(state,'worklet/library',2)
    if plans is not a.atom(None) and i.atom!=len(plans.args):raise Invalid('unexhausted portfolio demand')
    if offers.kind!='tuple' or not 1<=len(offers.args)<=2:raise Invalid('portfolio width')
    old=O.need(O.need(fields[4],'library/program-bundle')[0],'library/program-state',6)[0]
    names={e.args[0].args[0] for e in old.args}
    for e in offers.args:
        r,e0,e1,k=O.need(e,'definition/program-origin',4)
        if r.args[0] in names or not V.compatible(a,r.args[1],goal):raise Invalid('foreign or repeated portfolio offer')
        names.add(r.args[0])
    return root,snap,key,demand,offers.args,horizon.atom,quota.atom

def admit(en,entry):
    # No result/memo transport. The ordinary learned interpreter and kernel
    # still have to solve and check every application.
    rule,e0,e1,key=entry.args;n=rule.args[0]
    if n in en.learn.dispatch.names or len(en.learn.entries)>=en.learn.cap:raise Invalid('portfolio admission guard')
    en.learn.dispatch.admit(rule);en.learn.entries.append(entry);en.learn.keys.add(key)
    en.learn.hits[n]=0;en.learn.failures[n]=0;en.learn.validated[n]=set()
    en.learn.examples.setdefault(key,e0.args[2])
    return rule

def run_trial(e,t,mask,full_wire=False):
    from .discovery import Discovery
    a=e.a;outer=e.m
    root,snap,key,demand,offers,horizon,quota=parts(a,t)
    if type(mask) is not int or not 0<=mask<1<<len(offers):raise Invalid('portfolio arm')
    start=outer.paid
    if not full_wire:
        wire=a.pack(snap);kw=a.pack(key)
        ew=[a.pack(x) for i,x in enumerate(offers) if mask&(1<<i)]
    tm=M.TrialMeter(outer,quota);b=RuntimeArena(tm)
    steps=clone=activation=execution=0;phase='clone';status='trial-incomplete'
    results=a.seq();cert=a.atom(None);trace=a.seq();rw=cw=None;ids=()
    old=a.m
    if full_wire:a.m=tm
    try:
        if full_wire:wire=a.pack(snap);kw=a.pack(key)
        s=b.unpack(wire)
        trusted=b.unpack(e.a.pack(e.recursive.inherited_rows())) if e.recursive.inherited else None
        choice_trusted=b.unpack(e.a.pack(e.choices.inherited)) if e.choices.enabled else None
        fork=Discovery.restore_object(b,tm,s.args[0],e.config,s,trusted,choice_trusted)
        clone=tm.paid;phase='activation';j=fork.agenda.jobs[b.unpack(kw)]
        if full_wire:ew=[a.pack(x) for i,x in enumerate(offers) if mask&(1<<i)]
        plans,i=O.need(j.state,'worklet/library',2)
        if plans is b.atom(None):plans=b.seq(*fork.learn.candidates(fork.tasks.goal(j.task)))
        if i.atom!=len(plans.args):raise Invalid('portfolio demand not exhausted')
        new=[admit(fork,b.unpack(w)) for w in ew]
        j.state=b.call('worklet/library',b.seq(*plans.args,*new),i)
        activation=tm.paid-clone;phase='search'
        before=set(fork.tasks.memo)
        while steps<horizon and fork.status=='searching':
            fork.expand();steps+=1
        status=fork.status
        if status=='certificate_candidate':C.replay(b,tm,fork.root_task,fork.certificate)
        r=b.seq(*(r for q,r in fork.tasks.memo.items() if q.op=='task/prove' and q not in before))
        rw=b.pack(r);tm.pay('portfolio_trial_trace',1+len(fork.events))
        ids=tuple(x['worklet'] for x in fork.events if x['status']=='worklet_slice')
        if status=='certificate_candidate':cw=b.pack(fork.certificate)
        if full_wire:
            # Wire transport is real trial work; a cap hit discards partial
            # evidence while retaining all paid units and original state.
            rr=a.unpack(rw);tt=a.seq(*(a.atom(i) for i in ids));cc=a.unpack(cw) if cw is not None else cert
            results,trace,cert=rr,tt,cc
        execution=tm.paid-clone-activation
    except M.TrialOuterStop:raise
    except Stop:status='trial-incomplete'
    except Invalid:status='trial-invalid'
    finally:a.m=old
    if status in ('trial-invalid','trial-incomplete'):
        if phase=='clone':clone=tm.paid
        elif phase=='activation':activation=tm.paid-clone
        else:execution=tm.paid-clone-activation
    elif not full_wire:
        results=a.unpack(rw);trace=a.seq(*(a.atom(i) for i in ids))
        if cw is not None:cert=a.unpack(cw)
    paid=outer.paid-start
    return a.call('evidence/portfolio-trial',t,a.atom(mask),a.symbol(status),a.atom(steps),a.atom(clone),
                  a.atom(activation),a.atom(execution),a.atom(paid),results,cert,trace)

def trial_parts(a,t,row,mask):
    bound,arm,status,steps,clone,activation,work,paid,results,cert,trace=O.need(row,'evidence/portfolio-trial',11)
    root,snap,key,demand,offers,horizon,quota=parts(a,t)
    if bound is not t or arm.atom!=mask or not 0<=mask<1<<len(offers) or status.atom not in ('searching','unresolved','certificate_candidate','trial-incomplete','trial-invalid'):
        raise Invalid('portfolio arm binding')
    if any(type(x.atom) is not int or x.atom<0 for x in (steps,clone,activation,work,paid)) or steps.atom>horizon or clone.atom+activation.atom+work.atom>min(paid.atom,quota):
        raise Invalid('portfolio trial accounting')
    if results.kind!='tuple' or trace.kind!='tuple':raise Invalid('portfolio evidence shape')
    complete=status.atom not in ('trial-incomplete','trial-invalid')
    if complete:
        if len(trace.args)!=steps.atom or not trace.args or trace.args[0].atom!=key.args[0].atom or (status.atom=='searching' and steps.atom!=horizon) or any(type(x.atom) is not int or x.atom<0 for x in trace.args):
            raise Invalid('portfolio trial trace')
    elif results.args or trace.args:raise Invalid('partial portfolio evidence')
    old=O.need(snap.args[6],'runtime/task-graph',6)[1]
    existing={r.args[0] for r in old.args};keys=set()
    for r in results.args:
        q,v,p=O.need(r,'task/result',3)
        if q.op!='task/prove' or q in existing or q in keys or v is not C.result_value(a,q):raise Invalid('foreign portfolio result')
        C.proof_parts(a,q,p);keys.add(q)
    if status.atom=='certificate_candidate':C.proof_parts(a,root,cert)
    elif cert is not a.atom(None):raise Invalid('unproved portfolio root')
    return status.atom,activation.atom+work.atom,keys

def choose(a,t,rows):
    offers=parts(a,t)[4]
    if len(rows)!=1<<len(offers):raise Invalid('missing portfolio arms')
    values=[trial_parts(a,t,r,i) for i,r in enumerate(rows)]
    if any(s in ('trial-incomplete','trial-invalid') for s,_,_ in values):return 0,'incomplete-arms'
    s0,c0,k0=values[0];eligible=[]
    for i,(s,c,k) in enumerate(values[1:],1):
        if s=='certificate_candidate' and (s0!='certificate_candidate' or c<c0):eligible.append((0,c,i))
        elif s0==s=='searching' and k0<=k and c<=c0 and (k0<k or c<c0):eligible.append((1,c,i))
    if not eligible:return 0,'no-checked-dominance'
    return min(eligible)[2],'observed-marginal-dominance'

def report(a,m,t,rows):
    chosen,why=choose(a,t,rows);root=parts(a,t)[0];requests=[]
    for r in rows:
        if r.args[2].atom=='certificate_candidate':requests.append((root,r.args[9]))
        requests.extend((q,p) for q,v,p in (O.need(x,'task/result',3) for x in r.args[8].args))
    C.replay_bundle(a,m,requests);m.pay('portfolio_compare',1+len(rows))
    return a.call('evidence/portfolio-selection',t,a.seq(*rows),a.atom(chosen),a.symbol(why))

def binding(a,t,p):
    bound,rows,chosen,why=O.need(p,'evidence/portfolio-selection',4)
    if bound is not t or rows.kind!='tuple' or (chosen.atom,why.atom)!=choose(a,t,rows.args):raise Invalid('foreign portfolio selection')
    return a.call('result/observed-portfolio',p)
