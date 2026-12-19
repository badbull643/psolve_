"""Measured self-application to the actual typed construction frontier.

V130 bounded cost-ordered agenda, V137–160 paid policy experiments, and
V169/N182 economic retention. A policy is B data, not a mathematical
procedure or a replacement for the checked construction/proof runtime.
Only the ordered planner prefix is varied, not the admitted grammar.
"""
from . import base_objects as O, construction as GC, dependent_build as DB
from . import meta_policy as M, construction_economics as EC, strategy_composition as SC
from .residual_unified import Stop
from .program_kernel import Invalid

MAX_POLICIES=2
MIN_SAMPLES=2
MAX_SAMPLES=4
MAX_TRIAL=24000
MIN_TRIAL=6000


def key(a,t):
    _,types,_,pattern=O.need(t,'task/synthesize',4)
    return a.call('strategy/construction-class',types,pattern)


def prefix(a,memo,cut):
    if type(cut) is not int or not 0<=cut<=len(memo):raise Invalid('construction policy prefix')
    rows=[]
    for i,r in enumerate(memo.values()):
        if i>=cut:break
        a.pay('construction_policy_prefix')
        rows.append(r)
    return tuple(rows)


def history(a,t,memo,cut,rows0=None,factored=False):
    """Reify successful candidate positions from actual checked episodes."""
    k=key(a,t);rows=[];seen=set()
    for r in (prefix(a,memo,cut) if rows0 is None else rows0):
        q,v,p=r.args
        if q.op!='task/synthesize' or q is t or key(a,q) is not k:continue
        inputs=(q.args[0],q.args[2])
        if inputs==(t.args[0],t.args[2]) or inputs in seen:continue
        _,s,_=O.need(p,'evidence/synthesis',3)
        _,_,defs,i,_=GC.state_parts(a,q,s,memo)
        if i.atom>=len(defs.args):raise Invalid('construction policy source cursor')
        seen.add(inputs);rows.append(a.call('strategy/frontier-source' if factored else 'strategy/frontier-sample',q if factored else r,a.atom(i.atom+1)))
    return a.seq(*rows[-MAX_SAMPLES:])


def sample_receipt(a,row,memo):
    if row.op=='strategy/frontier-source':
        q,i=O.need(row,row.op,2);a.pay('strategy_source_lookup')
        r=memo.get(q)
        if r is None or r.args[0] is not q:raise Invalid('foreign strategy source')
        return r
    r,i=O.need(row,'strategy/frontier-sample',2)
    DB.checked(r,memo);return r


def policy(a,n):
    return a.call('strategy/construction-frontier',a.atom(n))


def parts(a,t,memo):
    fields=O.need(t,'task/construction-policy')
    if len(fields) not in (9,10):raise Invalid('construction policy arity')
    anchor,target,cut,k,samples,base,candidate,quota=fields[:8]
    previous=fields[-1]
    frozen_rows=prefix(a,memo,cut.atom)
    frozen=SC.Memo(isinstance(memo,SC.Memo) and memo.enabled);frozen.update((r.args[0],r) for r in frozen_rows)
    GC.parts(a,target,frozen)
    if anchor is not target.args[0] or k is not key(a,target):raise Invalid('construction policy target')
    if samples is not history(a,target,memo,cut.atom,frozen_rows,len(fields)==10 and isinstance(memo,SC.Memo) and memo.enabled) or len(samples.args)<MIN_SAMPLES:
        raise Invalid('construction policy source population')
    n=max(s.args[1].atom for s in samples.args)
    limit=GC.cap(target)
    if not 1<=n<limit or base is not policy(a,limit) or candidate is not policy(a,n):
        raise Invalid('construction policy proposal')
    if type(quota.atom) is not int or not MIN_TRIAL<=quota.atom<=MAX_TRIAL:raise Invalid('construction policy quota')
    # A revision requires an actual checked predecessor and an observed
    # successful full-frontier fallback under that predecessor. A timeout
    # or absent route is not a certificate that a policy is invalid.
    older=[r for r in frozen_rows if r.args[0].op=='task/construction-policy' and r.args[0].args[3] is k]
    if previous is a.atom(None):
        if older:raise Invalid('missing construction policy predecessor')
    else:
        if len(older)!=1 or older[0] is not previous:raise Invalid('foreign construction policy predecessor')
        old=selected(a,target,previous,frozen)
        if not old<n<limit or not any(rolled(sample_receipt(a,s,memo),previous,a,memo) for s in samples.args):
            raise Invalid('construction policy revision without checked rollback')
    if len(fields)==10:
        gate=EC.quote(a,target,frozen_rows,n,None if previous is a.atom(None) else previous)
        if fields[8] is not gate or gate.args[-1].atom!='purchase':raise Invalid('unfunded construction policy')
    return target,cut.atom,k,samples,base,candidate,quota.atom


def allowed_parent(a,parent,t,memo):
    target,_,k,*_=parts(a,t,memo)
    return parent is not None and parent.op=='task/synthesize' and key(a,parent) is k


def selected(a,target,r,memo):
    t,v,p=DB.checked(r,memo)
    _,source,_,k,_,base,candidate,_=O.need(t,'task/construction-policy')[:8]
    if key(a,target) is not k:raise Invalid('construction policy class')
    bound,rows,choice,why=O.need(p,'evidence/construction-policy',4)
    if bound is not t or v is not a.call('result/construction-policy',p) or choice not in (base,candidate):
        raise Invalid('foreign construction policy receipt')
    # Result replay occurs at installation/restore. No concrete old result
    # is returned as the result of the new synthesis.
    return choice.args[0].atom


def rolled(r,policy_receipt,a=None,memo=None):
    if r.args[0].op!='task/synthesize':return False
    s=r.args[2].args[1]
    if s.op!='worklet/synthesis-frontier':return False
    if s.args[5].op=='strategy/guarded-composition':
        from .strategy_composition import resolve
        if a is None or memo is None:raise Invalid('strategy rollback requires owning memo')
        return s.args[6].atom>s.args[5].args[1].args[0].atom and resolve(a,s.args[5],memo) is policy_receipt
    return s.args[6].atom==GC.cap(r.args[0]) and s.args[5] is policy_receipt


def opportunity(a,m,t,memo,active,unresolved,economic=False,observe=None,index=None):
    """Bounded revisions from actual live checked episodes and paid trials."""
    k=key(a,t);policies=0;prior=None;previous=a.atom(None);old=0
    # The optional index is a runtime-owned ordered projection of the memo.
    # Full frozen prefix and independent validation still occur on purchase.
    checked_policies=memo if index is None else tuple(r.args[0] for r in index['task/construction-policy'])
    checked_syntheses=None if index is None else index['task/synthesize']
    for q in (*checked_policies,*active,*unresolved):
        m.pay('construction_policy_scan')
        if q.op=='task/construction-policy':
            policies+=1
            if q.args[3] is k:prior=q
    if prior is not None:
        if prior in memo:
            r=memo[prior];old=selected(a,t,r,memo)
            if old==GC.cap(t):return None
            # A checked rollback can ask a second evidence-driven policy
            # question: what prefix covers the actual later success?
            reverted=False
            for receipt in (memo.values() if checked_syntheses is None else checked_syntheses):
                m.pay('construction_policy_rollback_scan')
                if rolled(receipt,r,a,memo):reverted=True;break
            if not reverted:return r
            previous=r
        elif prior in active:return prior
        else:return None
    if policies>=MAX_POLICIES:return None
    quota=min(MAX_TRIAL,(m.cap-m.paid)//8)
    if quota<MIN_TRIAL:return None
    cut=len(memo);samples=history(a,t,memo,cut,checked_syntheses,economic and isinstance(memo,SC.Memo) and memo.enabled)
    if len(samples.args)<MIN_SAMPLES:return None
    n=max(s.args[1].atom for s in samples.args)
    if n>=GC.cap(t) or n<=old or (previous is not a.atom(None) and not any(rolled(sample_receipt(a,s,memo),previous,a,memo) for s in samples.args)):
        return None
    gate=()
    if economic:
        q=EC.quote(a,t,prefix(a,memo,cut) if checked_syntheses is None else checked_syntheses,n,None if previous is a.atom(None) else previous)
        if observe is not None:observe(q)
        if q.args[-1].atom!='purchase':return None
        gate=(q,)
    return a.call('task/construction-policy',t.args[0],t,a.atom(cut),k,samples,
                  policy(a,GC.cap(t)),policy(a,n),a.atom(quota),*gate,previous)


def trial(a,outer,t,arm,memo):
    """Matched planner executions on the exact same immutable B prefix.

    No cloned proof graph or cache warming advantage. Each arm has a new
    Planner and a distinct charging meter forwarding to the original
    mission; canonical B construction is paid even for interned nodes.
    Freeze the export cache for both arms to keep paid counts reproducible.
    This is a planner trial, not a fork of the whole proof solver.
    """
    target,cut,k,samples,base,candidate,quota=parts(a,t,memo)
    if arm not in (base,candidate):raise Invalid('foreign construction policy arm')
    frozen=SC.Memo(isinstance(memo,SC.Memo) and memo.enabled);frozen.update((r.args[0],r) for r in prefix(a,memo,cut))
    tm=M.TrialMeter(outer,quota);previous=a.m;export=a.frozen_export
    a.m=tm;a.frozen_export=True
    result=None;status='incomplete';setup=0;paid=0
    try:
        # Both arms use the very same proven memo prefix, with a local
        # read-only-by-contract dictionary. No proof task is executed.
        tm.pay('construction_policy_context',1+len(frozen));setup=tm.paid
        origins,defs=GC.plan(a,target,frozen,cut,arm.args[0].atom)
        paid=tm.paid-setup
        result=a.seq(origins,defs)
        status='checked'
    except M.TrialOuterStop:raise
    except Stop:paid=tm.paid-setup
    finally:a.m=previous;a.frozen_export=export
    if status!='checked':result=a.atom(None)
    return a.call('evidence/construction-policy-arm',t,arm,a.symbol(status),
                  a.atom(setup),a.atom(paid),a.atom(tm.paid),result)


def arm_parts(a,t,row,arm,memo,quota=None):
    if quota is None:_,_,_,_,_,_,quota=parts(a,t,memo)
    bound,policy0,status,clone,paid,total,result=O.need(row,'evidence/construction-policy-arm',7)
    if bound is not t or policy0 is not arm or status.atom not in ('checked','incomplete'):
        raise Invalid('construction policy arm binding')
    if any(type(x.atom) is not int or x.atom<0 for x in (clone,paid,total)) or clone.atom+paid.atom>total.atom or total.atom>quota:
        raise Invalid('construction policy accounting')
    if status.atom=='checked':
        if result.kind!='tuple' or len(result.args)!=2 or any(x.kind!='tuple' for x in result.args):
            raise Invalid('construction policy result')
        if len(result.args[1].args)>arm.args[0].atom:raise Invalid('construction policy arm length')
    elif result is not a.atom(None):raise Invalid('incomplete construction policy result')
    return row


def report(a,t,rows,memo):
    _,_,_,_,base,candidate,quota=parts(a,t,memo)
    if len(rows)!=2:raise Invalid('construction policy trial count')
    r0,r1=(arm_parts(a,t,row,arm,memo,quota) for row,arm in zip(rows,(base,candidate)))
    choice=base;reason='incomplete'
    if all(r.args[2].atom=='checked' for r in rows):
        old,new=r0.args[-1],r1.args[-1]
        agrees=old.args[0] is new.args[0] and new.args[1].args==old.args[1].args[:candidate.args[0].atom]
        if not agrees:reason='frontier-different'
        elif len(new.args[1].args)>=len(old.args[1].args):reason='no-prefix-reduction'
        elif r1.args[4].atom>=r0.args[4].atom or r1.args[5].atom>=r0.args[5].atom:reason='no-paid-improvement'
        else:choice=candidate;reason='checked-prefix-improvement'
    return a.call('evidence/construction-policy',t,a.seq(*rows),choice,a.symbol(reason))


class ReplayMeter:
    """Replay-only local ledger for deterministic arm measurement.

    It is used only for checkpoint validation when the worker's arena has
    no live meter. During a live policy trial all work uses the outer meter.
    """
    deadline=float('inf')
    def pay(self,k,n=1):pass


def replay_arm(a,t,row,arm,memo,outer=None):
    arm_parts(a,t,row,arm,memo)
    if trial(a,(a.m if a.m is not None else ReplayMeter()) if outer is None else outer,t,arm,memo) is not row:
        raise Invalid('construction policy arm replay differs')


def economics(a,p):
    _,rows,choice,reason=O.need(p,'evidence/construction-policy',4)
    incumbent,alternate=rows.args
    work=sum(r.args[5].atom for r in rows.args)
    saving=incumbent.args[4].atom-alternate.args[4].atom if reason.atom=='checked-prefix-improvement' else 0
    # Lower bound on paid planning reuses to recover *arm-local* costs,
    # not a prediction about the next problem or all coordinator overhead.
    payback=(work+saving-1)//saving if saving>0 else None
    return a.call('evidence/construction-economics',p,a.atom(work),a.atom(saving),a.atom(payback))


def result(a,p):
    O.need(p,'evidence/construction-policy',4)
    return a.call('result/construction-policy',p)


def binding(a,t,p,memo,verify=False,outer=None):
    bound,rows,choice,why=O.need(p,'evidence/construction-policy',4)
    if bound is not t or rows.kind!='tuple' or report(a,t,rows.args,memo) is not p:
        raise Invalid('construction policy report differs')
    if verify:
        _,_,_,_,base,candidate,_=parts(a,t,memo)
        for row,arm in zip(rows.args,(base,candidate)):replay_arm(a,t,row,arm,memo,outer)
    return result(a,p)
