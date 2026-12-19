"""Whole-continuation experiments on runtime-generated B strategy portfolios.

A portfolio is a scoped dispatch decision, NOT a mathematical procedure.
No trial result is installed in the live proof/task memo. The common prefix,
actual branch execution (including failed work), and all witness transports
are paid by the original mission. The selected route is used prospectively.
"""
from . import base_objects as O, construction_policy as SP
from . import meta_policy as M
from .structural_runtime import RuntimeArena
from .program_kernel import Invalid
from .residual_unified import Stop

MAX_STEPS=1800
MAX_QUOTA=1600000
MIN_QUOTA=60000

def sources(a,s):
    """Ordered exact class/source pairs: checked policy and pending demands."""
    _,rows,_,_,_,_=O.need(s.args[6],'runtime/task-graph',6)
    _,jobs,*_=M.agenda_parts(s.args[5])
    found={}
    for r in rows.args:
        q=r.args[0];a.pay('strategy_episode_source')
        if q.op=='task/construction-policy' and r.args[2].args[3].atom=='checked-prefix-improvement':
            found[q.args[3]]=q
    for j in jobs.args:
        a.pay('strategy_episode_source')
        state=j.args[4]
        if state.op=='worklet/synthesis-policy':
            q,=O.need(state,state.op,1)
            if q.op!='task/construction-policy':raise Invalid('episode pending policy')
            found[q.args[3]]=q
    return a.seq(*(a.seq(k,q) for k,q in found.items()))

def portfolio(a,src,mask):
    return a.call('strategy/path-portfolio',a.seq(*(a.call('strategy/class-route',k,a.symbol('direct' if mask&(1<<i) else 'adaptive')) for i,(k,_) in enumerate(r.args for r in src.args))))

def request(a,s,width,quota):
    src=sources(a,s)
    if not width<=len(src.args)<=SP.MAX_POLICIES:return None
    return a.call('task/strategy-episode',s.args[2],s,src,a.atom(quota),a.atom(MAX_STEPS))

def parts(a,t):
    root,s,src,quota,horizon=O.need(t,'task/strategy-episode',5)
    O.need(s,'search/v212-fusion-snapshot',18)
    if root is not s.args[2] or root.op not in ('task/build','task/service','task/synthesize') or not 1<=len(src.args)<=SP.MAX_POLICIES or src is not sources(a,s):
        raise Invalid('episode source binding')
    if type(quota.atom) is not int or not MIN_QUOTA<=quota.atom<=MAX_QUOTA or horizon.atom!=MAX_STEPS:
        raise Invalid('episode limits')
    return s,src,quota.atom,horizon.atom

def checked_projection(a,r,memo):
    """Evidence comparison only. Substitute only exact owned checked receipts.

    Keep raw outputs and task identity. Synthesis definition/provenance is
    intentionally not the observation; no equivalence rule or reuse licence.
    """
    seen={}
    def visit(x):
        if x in seen:return seen[x]
        a.pay('strategy_episode_output_visit')
        if x.op=='task/result' and len(x.args)==3 and memo.get(x.args[0]) is x:
            q,v,p=x.args
            if q.op=='task/synthesize':
                _,service=O.need(v,'result/synthesis',2)
                v,=O.need(service.args[1],'result/checked-service',1)
            y=a.call('strategy/checked-output',q,visit(v))
        else:
            children=tuple(visit(c) for c in x.children)
            y=x if children==x.children else a.make(x.kind,children,x.atom)
        seen[x]=y
        return y
    return visit(r)

def execute(a,outer,t,mask,config):
    from .discovery import Discovery
    s,src,quota,horizon=parts(a,t)
    if type(mask) is not int or not 0<=mask<1<<len(src.args):raise Invalid('episode arm')
    route=portfolio(a,src,mask)
    tm=M.TrialMeter(outer,quota);b=RuntimeArena(tm)
    before=a.m;freeze=a.frozen_export;a.m=tm;a.frozen_export=True
    phase='clone';clone=selection=work=steps=0;status='incomplete';witness=None;telemetry=None
    try:
        prefix=b.unpack(a.pack(s));routes=b.unpack(a.pack(route))
        fork=Discovery.restore_object(b,tm,prefix.args[0],config,prefix)
        clone=tm.paid;phase='selection'
        fork.strategy_episode.forked=True;fork.strategy_episode.install(routes)
        selection=tm.paid-clone;phase='execution'
        while steps<horizon and fork.status=='searching':
            fork.expand();steps+=1
        status=fork.status
        if status=='evidence_candidate':
            continuation=tm.paid-clone-selection
            r=fork.tasks.memo.get(fork.task)
            if r is None or fork.tasks.active:raise Invalid('episode root not checked')
            result=checked_projection(b,r,fork.tasks.memo)
            # Compare all synthesis demands by exact task identity and raw
            # output, independently of scheduler/memo insertion order.
            observed=b.seq(*(checked_projection(b,r,fork.tasks.memo) for q,r in fork.tasks.memo.items() if q.op=='task/synthesize'))
            witness=a.unpack(b.pack(b.seq(result,observed)))
            counters=dict.fromkeys(('construction_purchase_decision','construction_policy_trial','construction_policy_checked',
                'construction_policy_reused','construction_policy_consumed','construction_policy_rollback',
                'shared_task_result','shared_task_pending','worklet_suspended','worklet_resumed'),0)
            tm.pay('strategy_episode_event_scan',1+len(fork.events))
            for event in fork.events:
                if event['status'] in counters:counters[event['status']]+=1
            telemetry=dict(continuation_paid=continuation,comparison_paid=tm.paid-clone-selection-continuation,events=counters)
        work=tm.paid-clone-selection
    except M.TrialOuterStop as exc:
        # An inner planner trial forwards its enclosing meter's Stop. If
        # that is THIS episode's local ceiling, retain an incomplete arm.
        # A real mission cap/wall Stop still propagates unchanged.
        if not isinstance(exc.__cause__,M.TrialStop):raise
        status='incomplete';witness=None;telemetry=None
    except Stop:status='incomplete';witness=None;telemetry=None
    except Invalid:status='invalid';witness=None;telemetry=None
    finally:a.m=before;a.frozen_export=freeze
    if phase=='clone':clone=tm.paid
    elif phase=='selection':selection=tm.paid-clone
    else:work=tm.paid-clone-selection
    return a.call('evidence/strategy-episode-arm',route,a.symbol(status),a.atom(steps),a.atom(clone),a.atom(selection),a.atom(work),a.atom(tm.paid),witness or a.atom(None),a.datum(dict(tm.count)),a.datum(telemetry))

def comparable(a,row,base):
    if row.args[1].atom!='evidence_candidate' or base.args[1].atom!='evidence_candidate':return False
    x,xs=row.args[7].args;y,ys=base.args[7].args
    a.pay('strategy_episode_compare',1+len(xs.args)+len(ys.args))
    # Exact B identities in one owning arena; never compare just counts.
    return x is y and len(xs.args)==len(ys.args) and set(xs.args)==set(ys.args)

def selection(a,t,rows):
    _,src,quota,horizon=parts(a,t)
    if len(rows)!=1<<len(src.args):raise Invalid('episode arm population')
    for mask,r in enumerate(rows):
        route,status,steps,clone,activation,work,paid,witness,counts,telemetry=O.need(r,'evidence/strategy-episode-arm',10)
        if route is not portfolio(a,src,mask) or status.atom not in ('incomplete','invalid','searching','unresolved','evidence_candidate'):
            raise Invalid('episode arm binding')
        if any(type(x.atom) is not int or x.atom<0 for x in (steps,clone,activation,work,paid)) or steps.atom>horizon or clone.atom+activation.atom+work.atom!=paid.atom or paid.atom>quota:
            raise Invalid('episode arm accounting')
        cs=a.value(counts)
        if type(cs) is not dict or any(type(n) is not int or n<0 for n in cs.values()) or sum(cs.values())!=paid.atom:
            raise Invalid('episode charge breakdown')
        if status.atom=='evidence_candidate':
            if witness.kind!='tuple' or len(witness.args)!=2 or witness.args[1].kind!='tuple':raise Invalid('episode witness')
            data=a.value(telemetry)
            if type(data) is not dict or set(data)!={'continuation_paid','comparison_paid','events'} or any(type(data[k]) is not int or data[k]<0 for k in ('continuation_paid','comparison_paid')) or data['continuation_paid']+data['comparison_paid']!=work.atom or type(data['events']) is not dict or any(type(v) is not int or v<0 for v in data['events'].values()):
                raise Invalid('episode continuation accounting')
        elif witness is not a.atom(None) or telemetry is not a.atom(None):raise Invalid('unchecked episode witness')
    # Complete matching output only. Compare prospective work, not sunk
    # clone costs, while retaining every actual full arm charge separately.
    chosen=0
    if rows[0].args[1].atom=='evidence_candidate':
        eligible=[(r.args[4].atom+a.value(r.args[9])['continuation_paid'],i)
                  for i,r in enumerate(rows) if comparable(a,r,rows[0])]
        chosen=min(eligible)[1]
    return a.call('evidence/strategy-episode',t,a.seq(*rows),a.atom(chosen),rows[chosen].args[0])

class ReplayOuter:
    deadline=float('inf')
    def pay(self,k,n=1):pass

class Book:
    def __init__(self,a,width):
        self.a=a;self.width=width;self.armed=False;self.forked=False
        self.report=None;self.direct=set();self.begin=None;self.live=None
        self.coordinator=None;self.request=None

    def arm(self):
        if self.width and not self.forked and self.report is None and self.request is None:self.armed=True

    def install(self,route):
        a=self.a
        routes,=O.need(route,'strategy/path-portfolio',1)
        self.direct=set()
        for r in routes.args:
            k,mode=O.need(r,'strategy/class-route',2)
            a.pay('strategy_episode_install')
            if mode.atom=='direct':self.direct.add(k)
            elif mode.atom!='adaptive':raise Invalid('episode route mode')

    def bypass(self,t):
        if not self.direct:return False
        self.a.pay('strategy_episode_dispatch')
        return SP.key(self.a,t) in self.direct

    def maybe(self,e):
        if not self.armed or self.forked or self.report is not None or self.request is not None:return
        self.armed=False;a=self.a;m=e.m;begin=m.paid
        if e.root_task.op not in ('task/build','task/service','task/synthesize'):return
        # Small charged preflight: avoid serializing every unmet width.
        m.pay('strategy_episode_preflight',1+len(e.tasks.construction_index['task/construction-policy'])+len(e.agenda.jobs))
        keys={r.args[0].args[3] for r in e.tasks.construction_index['task/construction-policy'] if r.args[2].args[3].atom=='checked-prefix-improvement'}
        keys.update(j.state.args[0].args[3] for j in e.agenda.jobs.values() if j.state.op=='worklet/synthesis-policy')
        if not self.width<=len(keys)<=SP.MAX_POLICIES:return
        quota=min(MAX_QUOTA,(m.cap-m.paid)//(2*(1<<len(keys))))
        if quota<MIN_QUOTA:return
        # Inherited recursive definitions need separate custody; no blind
        # import or attempted fork of such a prefix.
        if e.recursive.inherited or e.acquisition is not None:return
        snap=e.snapshot_object();t=request(a,snap,self.width,quota)
        if t is None:return
        if e.config.get('strategy_recursive_tasks',True):
            from . import strategy_tasks as ST
            self.request=ST.search(a,t);self.begin=begin
            j=e.agenda.spawn(e.root_task,'meta','strategy-request',a.call('worklet/strategy-request',self.request),0)
            self.coordinator=j.key
            e.log(dict(status='strategy_recursive_requested',classes=len(keys),task=a.pack_evidence(self.request),paid=m.paid))
            return
        rows=tuple(execute(a,m,t,i,e.config) for i in range(1<<len(keys)))
        self.report=selection(a,t,rows);self.install(self.report.args[3])
        self.begin=begin
        self.record_selection(e)

    def record_selection(self,e):
        a=self.a;m=e.m;rows=self.report.args[1].args;begin=self.begin
        keys=self.report.args[0].args[2].args
        # Compact log preserves the full charge and exact selection; the
        # report (including snapshot and complete witnesses) is checkpointed.
        e.log(dict(status='strategy_episode_selected',classes=len(keys),selected=self.report.args[2].atom,
                   arms=[dict(status=r.args[1].atom,steps=r.args[2].atom,clone=r.args[3].atom,activation=r.args[4].atom,
                              execution=r.args[5].atom,paid=r.args[6].atom,counts=a.value(r.args[8]),telemetry=a.value(r.args[9])) for r in rows],
                   experiment_paid=m.paid-begin,paid=m.paid))
        self.live=m.paid

    def region(self,e):
        # Follow only this coordinator's live dependency links. Ordinary
        # root siblings stay ready but cannot advance during the comparison.
        if self.coordinator is None:return None
        m=e.m;root=e.root_task;out=[root];seen={root}
        pending=[e.tasks.links[self.coordinator][1]] if self.coordinator in e.tasks.links else []
        while pending:
            t=pending.pop();m.pay('strategy_region_visit')
            if t in seen:continue
            seen.add(t);out.append(t)
            for key in e.tasks.children.get(t,()):
                m.pay('strategy_region_link');pending.append(e.tasks.links[key][1])
            if t in e.tasks.waiting:pending.append(e.tasks.waiting[t])
        return out

    def snapshot(self):
        a=self.a
        if self.request is not None:
            return a.call('strategy/recursive-episode-state',self.request,self.coordinator or a.atom(None),
                          self.report or a.atom(None),a.atom(self.begin),a.atom(self.live))
        if not self.armed and self.report is None:return None
        return a.call('strategy/episode-state',a.atom(self.armed),self.report or a.atom(None),a.atom(self.begin),a.atom(self.live))

    @classmethod
    def restore(cls,a,width,wire,config,memo=None):
        b=cls(a,width)
        if wire is None:return b
        if wire.op=='strategy/recursive-episode-state':
            from . import strategy_tasks as ST
            req,job,report,begin,live=O.need(wire,wire.op,5)
            if not width or not config.get('strategy_recursive_tasks',True) or memo is None or req.op!=ST.KINDS[0]:raise Invalid('recursive episode checkpoint mode')
            ep,_,_=ST.parts(a,req)
            if ep.args[1].args[17].op=='strategy/episode-bundle' or len(ep.args[2].args)<width or type(begin.atom) is not int or begin.atom<0:raise Invalid('recursive episode prefix')
            b.request=req;b.begin=begin.atom
            b.coordinator=None if job is a.atom(None) else job
            if report is not a.atom(None):
                if b.coordinator is not None or type(live.atom) is not int or live.atom<begin.atom or memo.get(req) is None or memo[req].args[2].args[4] is not report:
                    raise Invalid('recursive episode result ownership')
                b.report=report;b.live=live.atom
                if b.live-b.begin<sum(r.args[6].atom for r in report.args[1].args):raise Invalid('recursive episode undercount')
                b.install(report.args[3])
            elif live.atom is not None or req in memo and b.coordinator is None:raise Invalid('unfinished recursive strategy episode')
            return b
        armed,report,begin,live=O.need(wire,'strategy/episode-state',4)
        if not width or type(armed.atom) is not bool:raise Invalid('episode checkpoint mode')
        b.armed=armed.atom
        if report is a.atom(None):
            if not b.armed or begin.atom is not None or live.atom is not None:raise Invalid('empty episode checkpoint')
            return b
        if b.armed or type(begin.atom) is not int or type(live.atom) is not int or not 0<=begin.atom<=live.atom:raise Invalid('episode timing')
        t,rows,chosen,route=O.need(report,'evidence/strategy-episode',4)
        s,src,quota,horizon=parts(a,t)
        if len(src.args)<width or s.args[17].op=='strategy/episode-bundle':raise Invalid('nested episode checkpoint')
        if selection(a,t,rows.args) is not report:raise Invalid('episode selection replay')
        # Independently reproduce actual bounded trial evidence; no result
        # enters the live memo. Resume validation uses the existing freeze.
        for i,row in enumerate(rows.args):
            if execute(a,a.m if a.m is not None else ReplayOuter(),t,i,config) is not row:
                raise Invalid('episode trial replay differs')
        if live.atom-begin.atom<sum(r.args[6].atom for r in rows.args):raise Invalid('episode undercount')
        b.report=report;b.begin=begin.atom;b.live=live.atom;b.install(route)
        return b
