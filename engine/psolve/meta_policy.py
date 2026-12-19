"""V137–160 live structural policy opportunities and charged fork trials.

Only actual ready tasks and paid work evidence generate a bounded priority
credit. Both alternatives execute the SAME strict Discovery engine from
the same immutable B prefix, under one shared outer budget. No evaluator
of mathematical carriers, no prior mathematical method, no external
teacher. The supplied meta search/acceptance contract is deliberately
small; it is not a general optimiser or proof of speed improvement.
"""
from collections import Counter
from . import base_objects as O,base_engine as B,scoped_proof as C
from .worklets import policy_parts,KINDS,agenda_parts,reserved_return
from .program_kernel import Invalid
from .residual_unified import Stop
from .structural_runtime import RuntimeArena

HORIZON=24
MAX_TRIAL=300_000
MIN_TRIAL=30_000
MAX_CREDIT=512


class TrialStop(Stop):pass
class TrialOuterStop(Stop):pass


class TrialMeter:
    def __init__(self,outer,cap):
        self.outer,self.cap=outer,cap;self.deadline=outer.deadline
        self.paid=0;self.count=Counter()
    def pay(self,k,n=1):
        if n<0:raise Invalid('negative trial work')
        if self.paid+n>self.cap:raise TrialStop('bounded policy trial')
        try:self.outer.pay('meta_trial_'+k,n)
        except Stop as exc:raise TrialOuterStop(str(exc)) from exc
        self.paid+=n;self.count[k]+=n


def opportunity(e):
    """V150 measured work and V144 ready task population, no math features."""
    a=e.a;m=e.m;w=e.agenda
    m.pay('meta_population_scan',1+len(w.jobs))
    ready=sorted((w.rank(j),j.ticket,j) for j in w.jobs.values() if j.status=='ready' and j.lane!='meta')
    if len(ready)<2:return None
    base=ready[0][2];totals={};rows={}
    for row in w.evidence:
        m.pay('meta_evidence_scan')
        pol,key,task,lane,kind,delta,spent,status=O.need(row,'evidence/worklet-slice',8)
        if pol is not w.policy or kind.atom not in KINDS[:-6]:continue
        n,c=totals.get(kind.atom,(0,0));totals[kind.atom]=(n+1,c+delta.atom)
        rows.setdefault(kind.atom,[]).append(row)
    alternatives=[]
    for rank,ticket,j in ready[1:]:
        if j.kind==base.kind or j.kind not in totals:continue
        n,c=totals[j.kind];credit=min(MAX_CREDIT,max(1,j.priority-ready[0][0]+1+c//n))
        predicted=(max(0,j.priority-credit),j.ticket)
        if predicted >= (ready[0][0],ready[0][1]):continue
        alternatives.append((c//n,rank,ticket,j,credit))
    if not alternatives:return None
    _,_,_,j,credit=min(alternatives)
    candidate=a.call('strategy/worklet-policy',a.call('strategy/priority-credit',a.symbol(j.kind),a.atom(credit)),a.atom(w.width),a.symbol('safe-transition'))
    if candidate is w.policy:return None
    population=a.seq(*(a.call('evidence/ready-worklet',q.key,q.task,a.symbol(q.kind),a.atom(q.priority),a.atom(q.ticket)) for _,_,q in ready))
    origin=a.call('evidence/policy-opportunity',w.policy,candidate,population,
                  a.seq(*rows[j.kind]),base.key,j.key)
    return candidate,origin


def request(a,root,snapshot,base,candidate,origin,quota):
    t=B.req(a,'policy',root,snapshot,base,candidate,origin,a.atom(HORIZON),a.atom(quota));parts(a,t);return t


def parts(a,t):
    root,snap,base,candidate,origin,horizon,quota=O.need(t,'task/policy',7)
    O.need(root,'task/prove',2)
    fields=O.need(snap,'search/v212-fusion-snapshot',18)
    if fields[2] is not root:raise Invalid('policy snapshot root')
    policy_parts(a,base);policy_parts(a,candidate)
    b,c,pop,rows,old,new=O.need(origin,'evidence/policy-opportunity',6)
    if b is not base or c is not candidate or base is candidate or pop.kind!='tuple' or rows.kind!='tuple' or old is new:
        raise Invalid('policy opportunity binding')
    if horizon.atom!=HORIZON or type(quota.atom) is not int or not MIN_TRIAL<=quota.atom<=MAX_TRIAL:
        raise Invalid('policy trial quota')
    groups,jobs,queue,stats,pol,evidence,dropped=agenda_parts(fields[5])
    if pol is not base:raise Invalid('policy prefix mismatch')
    # Scope the opportunity to actual frozen worklet population and slices.
    bk,bc=policy_parts(a,base);ck,cc=policy_parts(a,candidate)
    a.pay('meta_binding_scan',1+len(jobs.args)+len(evidence.args)+len(pop.args))
    ready=[]
    for row in jobs.args:
        key,task,lane,kind,state,telemetry,waiting=O.need(row,'worklet/state',7)
        priority,spent,ticket,status=a.value(telemetry)
        if status=='ready' and lane.atom!='meta':
            rank=max(0,priority-bc) if kind.atom==bk else priority
            ready.append((rank,ticket,key,task,kind,priority))
    ready.sort(key=lambda r:r[:2])
    if len(ready)!=len(pop.args) or len(ready)<2 or ready[0][2] is not old:raise Invalid('foreign ready population')
    for (_,ticket,key,task,kind,priority),row in zip(ready,pop.args):
        rk,rt,rkind,rp,rn=O.need(row,'evidence/ready-worklet',5)
        if (rk,rt,rkind)!=(key,task,kind) or rp.atom!=priority or rn.atom!=ticket:raise Invalid('foreign ready row')
    selected=next((r for r in ready[1:] if r[2] is new),None)
    if selected is None or selected[4].atom!=ck or selected[4] is ready[0][4]:raise Invalid('foreign candidate kind')
    actual=tuple(row for row in evidence.args if row.args[0] is base and row.args[4].atom==ck)
    if not actual or rows.args!=actual:raise Invalid('foreign policy work evidence')
    mean=sum(row.args[5].atom for row in actual)//len(actual)
    expected=min(MAX_CREDIT,max(1,selected[5]-ready[0][0]+1+mean))
    if cc!=expected or (max(0,selected[5]-cc),selected[1])>=ready[0][:2]:raise Invalid('foreign priority credit')
    return root,snap,base,candidate,origin,horizon.atom,quota.atom


def run_trial(e,t,policy):
    from .discovery import Discovery
    a=e.a;outer=e.m
    root,snap,base,candidate,origin,horizon,quota=parts(a,t)
    if policy is not base and policy is not candidate:raise Invalid('foreign policy trial')
    start=outer.paid;wire=a.pack(snap);policy_wire=a.pack(policy);tm=TrialMeter(outer,quota)
    b=RuntimeArena(tm);steps=0;clone_paid=0;search_paid=0
    status='trial-incomplete';results=a.seq();certificate=a.atom(None);trace=a.seq();cloned=False
    result_wire=certificate_wire=None;trace_ids=()
    try:
        s=b.unpack(wire);task=s.args[0]
        trusted=b.unpack(e.a.pack(e.recursive.inherited_rows())) if e.recursive.inherited else None
        choice_trusted=b.unpack(e.a.pack(e.choices.inherited)) if e.choices.enabled else None
        fork=Discovery.restore_object(b,tm,task,e.config,s,trusted,choice_trusted)
        if not fork.meta_attempted or fork.meta_job is not None:raise Invalid('recursive policy fork')
        start_checked=set(fork.tasks.memo)
        clone_paid=tm.paid;cloned=True
        trial_policy=b.unpack(policy_wire)
        fork.agenda.install(trial_policy)
        while steps<horizon and fork.status=='searching':
            fork.expand();steps+=1
        status=fork.status
        if status=='certificate_candidate':
            C.replay(b,tm,fork.root_task,fork.certificate)
        search_paid=tm.paid-clone_paid
        # Actual checked B results, not simulated reach or task counts.
        new=b.seq(*(r for q,r in fork.tasks.memo.items() if q.op=='task/prove' and q not in start_checked))
        result_wire=b.pack(new)
        tm.pay('policy_trace_record',1+len(fork.events))
        trace_ids=tuple(row['worklet'] for row in fork.events if row['status']=='worklet_slice')
        if status=='certificate_candidate':certificate_wire=b.pack(fork.certificate)
    except TrialOuterStop:
        raise # Global accounting/wall interruption must never become local fallback.
    except Stop:
        status='trial-incomplete';search_paid=max(0,tm.paid-clone_paid) if cloned else 0
        if not cloned:clone_paid=tm.paid
    except Invalid:
        status='trial-invalid';search_paid=max(0,tm.paid-clone_paid) if cloned else 0
        if not cloned:clone_paid=tm.paid
    if status not in ('trial-incomplete','trial-invalid'):
        # Outer exports are outside the local Stop handler: they cannot
        # silently swallow exhaustion of the original mission's meter.
        results=a.unpack(result_wire);trace=a.seq(*(a.atom(i) for i in trace_ids))
        if certificate_wire is not None:certificate=a.unpack(certificate_wire)
    paid=outer.paid-start
    return a.call('evidence/policy-trial',t,policy,a.symbol(status),a.atom(steps),a.atom(clone_paid),
                  a.atom(search_paid),a.atom(paid),results,certificate,trace)


def trial_parts(a,t,row,expected):
    bound,policy,status,steps,clone,search,paid,results,certificate,trace=O.need(row,'evidence/policy-trial',10)
    root,snap,base,candidate,origin,horizon,quota=parts(a,t)
    if bound is not t or policy is not expected or status.atom not in ('searching','unresolved','certificate_candidate','trial-incomplete','trial-invalid'):
        raise Invalid('policy trial binding')
    if any(type(v.atom) is not int or v.atom<0 for v in (steps,clone,search,paid)) or steps.atom>horizon or clone.atom+search.atom>min(paid.atom,quota) or results.kind!='tuple' or trace.kind!='tuple':raise Invalid('policy trial accounting')
    complete=status.atom not in ('trial-incomplete','trial-invalid')
    if complete:
        if len(trace.args)!=steps.atom or not trace.args or (status.atom=='searching' and steps.atom!=horizon):
            raise Invalid('policy trace length')
        # Installing the globally biased rank may prefer another worklet of
        # the selected kind; compute actual first by policy and ready order.
        kind,credit=policy_parts(a,policy)
        pop=origin.args[2]
        first=min(pop.args,key=lambda r:(max(0,r.args[3].atom-credit) if r.args[2].atom==kind else r.args[3].atom,r.args[4].atom))
        key=reserved_return(snap.args[5]) or first.args[0]
        if trace.args[0].atom!=key.args[0].atom:raise Invalid('foreign first trial worklet')
        if any(type(v.atom) is not int or v.atom<0 for v in trace.args):raise Invalid('policy trace id')
    elif results.args or trace.args:raise Invalid('incomplete trial evidence')
    keys=set()
    old=O.need(O.need(snap,'search/v212-fusion-snapshot',18)[6],'runtime/task-graph',6)[1]
    existing={r.args[0] for r in old.args}
    for r in results.args:
        task,value,proof=O.need(r,'task/result',3)
        if task.op!='task/prove' or task in keys or task in existing or value is not C.result_value(a,task):raise Invalid('foreign trial result')
        C.proof_parts(a,task,proof);keys.add(task)
    if status.atom=='certificate_candidate':C.proof_parts(a,root,certificate)
    elif certificate is not a.atom(None):raise Invalid('unproved branch certificate')
    return status.atom,steps.atom,search.atom,keys


def choose(a,t,r0,r1):
    root,snap,base,candidate,origin,horizon,quota=parts(a,t)
    s0,n0,c0,k0=trial_parts(a,t,r0,base);s1,n1,c1,k1=trial_parts(a,t,r1,candidate)
    if s0 in ('trial-incomplete','trial-invalid') or s1 in ('trial-incomplete','trial-invalid'):
        return base,'incomplete-trials'
    if s1=='certificate_candidate' and (s0!='certificate_candidate' or c1<c0):
        return candidate,'checked-root-or-lower-paid'
    if s0=='certificate_candidate':return base,'incumbent-root-retained'
    if s0==s1=='searching' and n0==n1==horizon and k0<=k1 and c1<=c0 and (k0<k1 or c1<c0):
        return candidate,'observed-prefix-dominance'
    return base,'no-checked-dominance'


def report(a,m,t,r0,r1):
    policy,why=choose(a,t,r0,r1)
    root=parts(a,t)[0]
    requests=[]
    for row in (r0,r1):
        if row.args[2].atom=='certificate_candidate':requests.append((root,row.args[8]))
        for task,value,proof in (O.need(r,'task/result',3) for r in row.args[7].args):requests.append((task,proof))
    C.replay_bundle(a,m,requests)
    m.pay('meta_policy_compare',1+len(r0.args[7].args)+len(r1.args[7].args))
    return a.call('evidence/policy-selection',t,r0,r1,policy,a.symbol(why))


def binding(a,t,p):
    bound,r0,r1,policy,why=O.need(p,'evidence/policy-selection',5)
    chosen,reason=choose(a,t,r0,r1)
    if bound is not t or chosen is not policy or why.atom!=reason:raise Invalid('foreign policy selection')
    return a.call('result/observed-policy',p)
