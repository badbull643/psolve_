"""V190 Node/Job/Agenda scheduling, with inspectable B continuations.

The old greenlet stacks and native proof producers are not imported. The
equivalent safe continuation boundaries are explicit B state objects.
All jobs use the caller's ONE meter. Rank uses only accumulated paid
structural work (no carrier sizes or mathematical estimates).
"""
from dataclasses import dataclass
from heapq import heappush, heappop, heapify
from . import base_objects as O
from .program_kernel import Invalid
from .residual_unified import Stop
from . import global_purchases as P

KINDS=('producer','edge','program','return','support','cut','build','repair-build','recursive-demand','recursive-call','information-demand','information-profile','representation-profile','synthesis','construction-policy','strategy-request','strategy-node','policy-request','policy-trial','portfolio-request','portfolio-trial')
RETURN_INTERVAL=4
LANES=('primitive','learned','context','return','support','cut','repair','recursive','information','meta','choice','goal','compose','compose-revision','goal-revision','proof-transfer','cold-search','cold-return','graph-transfer','cut-transfer','occurrence-search')

def agenda_parts(s):
    parts=O.need(s,'worklet/agenda')
    if parts and parts[-1].op in ('worklet/purchase-state','worklet/progress-purchase-state'):
        O.need(parts[-1],parts[-1].op,1);parts=parts[:-1]
    if len(parts) not in (7,8):raise Invalid('worklet agenda arity')
    if len(parts)==8:O.need(parts[7],'worklet/checked-returns',2)
    return parts[:7]

def reserved_return(s):
    # Inspect the same frozen return opportunity used by ordinary take().
    agenda_parts(s)
    if len(s.args)==7 or s.args[7].op!='worklet/checked-returns':return None
    credit,rows=O.need(s.args[7],'worklet/checked-returns',2)
    if type(credit.atom) is not int or not 0<=credit.atom<RETURN_INTERVAL or rows.kind!='tuple':raise Invalid('checked return queue shape')
    return rows.args[0].args[0] if credit.atom==RETURN_INTERVAL-1 and rows.args else None

def policy_parts(a,p):
    rank,width,boundary=O.need(p,'strategy/worklet-policy',3)
    if width.atom!=4 or boundary.atom!='safe-transition':raise Invalid('policy contract')
    if rank.kind=='symbol' and rank.atom=='paid-priority':return None,0
    kind,credit=O.need(rank,'strategy/priority-credit',2)
    if kind.atom not in KINDS[:-6] or type(credit.atom) is not int or not 1<=credit.atom<=512:raise Invalid('priority credit contract')
    return kind.atom,credit.atom



@dataclass
class Job:
    key:object
    task:object
    lane:str
    kind:str
    state:object
    priority:int
    spent:int=0
    ticket:int=-1
    status:str='new'
    waiting:object=None


class Group:
    def __init__(self,depth,revision):
        self.depth=depth;self.revision=revision;self.jobs={};self.counts={};self.producers={}


class Worklets:
    def __init__(self,a,m,cap,emit,width=4,checked_continuations=False,global_purchases=False,progress_purchases=False):
        self.a,self.m,self.cap,self.emit=a,m,cap,emit
        # A structural backpressure policy; it is not learned yet.
        self.width=width;self.job_cap=4*cap
        self.policy=a.call('strategy/worklet-policy',a.symbol('paid-priority'),a.atom(width),a.symbol('safe-transition'))
        self.bias_kind=None;self.bias_credit=0
        # V150 portable, exact scoped work evidence. A capped observation
        # record is not a proof that the policy is optimal. No evaluation
        # of arbitrary mathematical expressions or opaque operation registry.
        self.evidence=[];self.evidence_dropped=0
        self.groups={};self.jobs={};self.queue=[];self.next_id=0;self.sequence=0
        # Optional bounded FIFO opportunity for actual checked returns.
        # The original paid heap still controls all other dispatches.
        self.checked_continuations=checked_continuations
        self.return_ready={};self.return_credit=0
        self.purchases=P.ProgressObservations() if progress_purchases else P.Observations() if global_purchases else None
        self.created=self.resumed=self.cancelled=self.suspended=self.throttled=self.peak=0

    def event(self,k,j,**extra):
        self.emit(dict(status=k,worklet=j.key.args[0].atom,task=self.a.pack_evidence(j.task),
                       lane=j.lane,kind=j.kind,worklet_paid=j.spent,paid=self.m.paid,**extra))

    def open_group(self,t,depth,revision):
        if t in self.groups:raise Invalid('duplicate worklet group')
        self.m.pay('worklet_group_open');self.groups[t]=Group(depth,revision)

    def spawn(self,t,lane,kind,state,priority):
        if len(self.jobs)>=self.job_cap:raise Stop('worklet capacity')
        self.m.pay('worklet_spawn')
        key=self.a.call('worklet/id',self.a.atom(self.next_id));self.next_id+=1
        j=Job(key,t,lane,kind,state,priority);self.jobs[key]=j
        g=self.groups[t];g.jobs[key]=None
        if kind=='producer':
            if lane in g.producers:raise Invalid('duplicate worklet producer')
            g.producers[lane]=key
        else:g.counts[lane]=g.counts.get(lane,0)+1
        self.created+=1;self.peak=max(self.peak,len(self.jobs))
        self.push(j);self.event('worklet_created',j)
        return j

    def rank(self,j):return max(0,j.priority-self.bias_credit) if j.kind==self.bias_kind else j.priority

    def install(self,policy):
        kind,credit=policy_parts(self.a,policy)
        self.m.pay('worklet_policy_reheap',1+len(self.queue)+len(self.jobs))
        self.policy=policy;self.bias_kind=kind;self.bias_credit=credit
        self.queue=[(self.rank(j),j.ticket,j.key) for j in self.jobs.values() if j.status=='ready']
        heapify(self.queue)

    def push(self,j):
        self.m.pay('worklet_enqueue')
        if j.key not in self.jobs or j.status=='ready':raise Invalid('invalid worklet enqueue')
        j.status='ready';j.ticket=self.sequence;self.sequence+=1
        heappush(self.queue,(self.rank(j),j.ticket,j.key))

    def return_due(self):
        return self.checked_continuations and self.return_credit>=RETURN_INTERVAL-1 and bool(self.return_ready)

    def _consume_return(self,j):
        if j.key in self.return_ready:
            self.m.pay('worklet_return_consume');del self.return_ready[j.key]

    def take(self,meta=False,region=None,coordinator=None):
        if meta or region is not None:
            # Bounded reserved experiment, all ordinary ready work retained.
            self.m.pay('meta_ready_scan',1+len(self.queue))
            ready=[(p,n,k,i) for i,(p,n,k) in enumerate(self.queue) if k in self.jobs and self.jobs[k].ticket==n and self.jobs[k].status=='ready' and (self.jobs[k].lane=='meta' if region is None else self.jobs[k].task in region and (self.jobs[k].task is not region[0] or (k is coordinator if coordinator is not None else self.jobs[k].kind=='strategy-request')))]
            if not ready:return None
            p,n,k,i=min(ready);self.m.pay('meta_ready_reheap',len(self.queue));self.queue.pop(i);heapify(self.queue)
            j=self.jobs[k];j.status='running';self._consume_return(j);return j
        if self.checked_continuations:
            self.m.pay('worklet_return_scan')
            if self.return_due():
                key=next(iter(self.return_ready));ticket,dependency=self.return_ready[key];j=self.jobs[key]
                if j.status!='ready' or j.ticket!=ticket:raise Invalid('stale checked continuation')
                self.return_credit=0;self._consume_return(j);j.status='running'
                # The old heap ticket becomes stale, as in ordinary removal.
                self.event('worklet_checked_return_dispatched',j,dependency=self.a.pack_evidence(dependency))
                return j
        while self.queue:
            self.m.pay('worklet_dequeue')
            _,ticket,key=heappop(self.queue);j=self.jobs.get(key)
            if j is None or j.status!='ready' or j.ticket!=ticket:continue
            j.status='running'
            if self.checked_continuations:
                self.return_credit=min(RETURN_INTERVAL-1,self.return_credit+1);self._consume_return(j)
            return j
        return None

    def after_step(self,j,before,family=None,payoff=0,progress=None):
        # V190 accumulated paid scheduling without its native math cost prior.
        delta=self.m.paid-before;j.spent+=delta;extra={}
        if self.purchases is not None:
            if family is None:raise Invalid('missing purchase family')
            self.m.pay('global_purchase_quote',1+len(self.purchases.rows))
            inc=self.purchases.quote(family,delta);self.purchases.add(family,delta,payoff)
            old=j.priority;j.priority+=inc;floor=0
            if type(self.purchases) is P.Observations and family.startswith('structure-') and j.status=='running' and P.family(j)!=family:
                self.m.pay('global_purchase_requote',1+len(self.jobs))
                floor=min((x.priority for x in self.jobs.values() if x.status=='ready'),default=0)
                j.priority=max(j.priority,floor)
            extra=dict(purchase_family=family,purchase_payoff=payoff,purchase_increment=inc,purchase_before=old,purchase_floor=floor,purchase_after=j.priority)
            if isinstance(self.purchases,P.ProgressObservations):
                if progress is None or sum(progress)!=payoff:raise Invalid('missing root purchase evidence')
                extra['purchase_root_progress']=list(progress)
        else:j.priority+=max(1,delta)
        if j.key in self.jobs and j.status=='running':self.push(j)
        # Measurement overhead itself stays on the original ledger. Scope
        # is the actual job/task/policy and one observed transition, not a
        # learned estimate of how another job would behave.
        retained=len(self.evidence)<self.cap
        self.m.pay('worklet_evidence_record' if retained else 'worklet_evidence_drop')
        if retained:
            a=self.a
            self.evidence.append(a.call('evidence/worklet-slice',self.policy,j.key,j.task,
                a.symbol(j.lane),a.symbol(j.kind),a.atom(delta),a.atom(j.spent),a.symbol(j.status)))
        else:self.evidence_dropped+=1
        self.emit(dict(status='worklet_slice',worklet=j.key.args[0].atom,lane=j.lane,
                       kind=j.kind,delta=delta,worklet_paid=j.spent,outcome=j.status,
                       evidence_retained=retained,paid=self.m.paid,**extra))
        self.compact()

    def compact(self):
        if len(self.queue)>2*len(self.jobs)+64:
            self.m.pay('worklet_queue_compact',len(self.queue))
            self.queue=[(p,n,k) for p,n,k in self.queue
                        if k in self.jobs and self.jobs[k].status=='ready' and self.jobs[k].ticket==n]
            heapify(self.queue)

    def suspend(self,j,t):
        if j.status!='running' or j.waiting is not None:raise Invalid('invalid worklet suspension')
        self.m.pay('worklet_suspend');j.status='waiting';j.waiting=t;self.suspended+=1
        self.event('worklet_suspended',j,dependency=self.a.pack_evidence(t))

    def wake(self,key,t,checked=False):
        j=self.jobs.get(key)
        if j is None or j.status!='waiting' or j.waiting is not t:raise Invalid('foreign worklet wakeup')
        self.m.pay('worklet_wake');j.waiting=None;self.resumed+=1
        self.push(j);self.event('worklet_resumed',j,dependency=self.a.pack_evidence(t))
        if self.checked_continuations and checked:
            self.m.pay('worklet_return_admit');self.return_ready[key]=(j.ticket,t)

    def backpressure(self,j):
        g=self.groups[j.task]
        if g.counts.get(j.lane,0)<self.width:return False
        self.m.pay('worklet_backpressure');j.status='throttled';self.throttled+=1
        return True

    def remove(self,j,cancel=False,wake=True):
        if j.key not in self.jobs:raise Invalid('foreign worklet removal')
        self.m.pay('worklet_remove');self._consume_return(j)
        g=self.groups[j.task];del self.jobs[j.key];del g.jobs[j.key]
        self.event('worklet_cancelled' if cancel else 'worklet_finished',j)
        j.status='cancelled' if cancel else 'finished'
        if cancel:self.cancelled+=1
        if j.kind=='producer':del g.producers[j.lane]
        else:
            g.counts[j.lane]-=1
            if not g.counts[j.lane]:del g.counts[j.lane]
            p=self.jobs.get(g.producers.get(j.lane))
            if wake and p is not None and p.status=='throttled':self.push(p)
        return j.waiting

    def drop_group(self,t):
        if self.groups[t].jobs:raise Invalid('group still has worklets')
        self.m.pay('worklet_group_close');del self.groups[t]

    def snapshot(self):
        a=self.a;none=a.atom(None)
        groups=a.seq(*(a.seq(t,a.atom(g.depth),a.atom(g.revision)) for t,g in self.groups.items()))
        jobs=a.seq(*(a.call('worklet/state',j.key,j.task,a.symbol(j.lane),a.symbol(j.kind),
                    j.state,a.datum((j.priority,j.spent,j.ticket,j.status)),
                    j.waiting if j.waiting is not None else none) for j in self.jobs.values()))
        queue=a.seq(*(a.seq(a.atom(p),a.atom(n),k) for p,n,k in self.queue))
        stats=a.datum((self.next_id,self.sequence,self.created,self.resumed,self.cancelled,self.suspended,
                       self.throttled,self.peak,self.width))
        parts=(groups,jobs,queue,stats,self.policy,a.seq(*self.evidence),a.atom(self.evidence_dropped))
        if self.checked_continuations:
            parts+= (a.call('worklet/checked-returns',a.atom(self.return_credit),a.seq(*(a.seq(k,a.atom(ticket),dep) for k,(ticket,dep) in self.return_ready.items()))),)
        if self.purchases is not None:parts+=(self.purchases.wire(a),)
        return a.call('worklet/agenda',*parts)

    @classmethod
    def restore(cls,a,m,cap,emit,s,checked_continuations=False,memo=None,global_purchases=False,progress_purchases=False):
        parts=O.need(s,'worklet/agenda',7+int(checked_continuations)+int(global_purchases or progress_purchases))
        groups,jobs,queue,stats,policy,evidence,dropped=parts[:7]
        nxt,seq,created,resumed,cancelled,suspended,throttled,peak,width=a.value(stats)
        if any(type(n) is not int or n<0 for n in (nxt,seq,created,resumed,cancelled,suspended,throttled,peak)) or width!=4:
            raise Invalid('worklet statistics')
        o=cls(a,m,cap,emit,width,checked_continuations,global_purchases,progress_purchases)
        if global_purchases or progress_purchases:o.purchases=type(o.purchases).restore(a,parts[-1])
        o.bias_kind,o.bias_credit=policy_parts(a,policy);o.policy=policy
        if evidence.kind!='tuple' or len(evidence.args)>cap or type(dropped.atom) is not int or dropped.atom<0:
            raise Invalid('worklet evidence scope or cap')
        for row in evidence.args:
            pol,key,t,lane,kind,delta,spent,status=O.need(row,'evidence/worklet-slice',8)
            policy_parts(a,pol)
            if lane.atom not in LANES or kind.atom not in KINDS or any(type(x.atom) is not int or x.atom<0 for x in (delta,spent)) or spent.atom<delta.atom:
                raise Invalid('foreign worklet slice evidence')
            o.evidence.append(row)
        o.evidence_dropped=dropped.atom
        o.next_id,o.sequence,o.created,o.resumed,o.cancelled,o.suspended,o.throttled,o.peak=nxt,seq,created,resumed,cancelled,suspended,throttled,peak
        if len(jobs.args)>o.job_cap or len(groups.args)>cap:raise Invalid('worklet capacity')
        for row in groups.args:
            t,d,r=row.args
            if t in o.groups or any(type(x.atom) is not int or x.atom<0 for x in (d,r)):raise Invalid('worklet group')
            o.groups[t]=Group(d.atom,r.atom)
        for row in jobs.args:
            k,t,l,kind,state,telemetry,waiting=O.need(row,'worklet/state',7)
            p,spent,ticket,status=a.value(telemetry);kid,=O.need(k,'worklet/id',1)
            if (k in o.jobs or t not in o.groups or type(kid.atom) is not int or not 0<=kid.atom<nxt
                or l.atom not in LANES or kind.atom not in KINDS
                or status not in ('ready','waiting','throttled') or any(type(x) is not int or x<0 for x in (p,spent,ticket))):
                raise Invalid('worklet state')
            w=None if waiting is a.atom(None) else waiting
            if (status=='waiting')!=(w is not None):raise Invalid('worklet wait state')
            j=Job(k,t,l.atom,kind.atom,state,p,spent,ticket,status,w);o.jobs[k]=j;g=o.groups[t];g.jobs[k]=None
            if j.kind=='producer':
                if j.lane in g.producers:raise Invalid('duplicate producer')
                g.producers[j.lane]=k
            else:g.counts[j.lane]=g.counts.get(j.lane,0)+1
        live={}
        for row in queue.args:
            p,n,k=row.args;p,n=p.atom,n.atom
            if type(p) is not int or p<0 or type(n) is not int or not 0<=n<seq:raise Invalid('worklet queue entry')
            if n in live:raise Invalid('duplicate worklet queue ticket')
            live[n]=(p,k);o.queue.append((p,n,k))
        if any(o.queue[(i-1)//2][:2]>entry[:2] for i,entry in enumerate(o.queue) if i):
            raise Invalid('worklet queue order')
        for j in o.jobs.values():
            if j.status=='ready' and live.get(j.ticket)!=(o.rank(j),j.key):raise Invalid('missing ready worklet')
        if checked_continuations:
            credit,rows=O.need(parts[7],'worklet/checked-returns',2)
            if type(credit.atom) is not int or not 0<=credit.atom<RETURN_INTERVAL or rows.kind!='tuple' or len(rows.args)>len(o.jobs):raise Invalid('checked return queue shape')
            o.return_credit=credit.atom;previous=-1
            for row in rows.args:
                if row.kind!='tuple' or len(row.args)!=3:raise Invalid('checked return row')
                k,ticket,dep=row.args;j=o.jobs.get(k)
                if j is None or j.status!='ready' or type(ticket.atom) is not int or ticket.atom!=j.ticket or ticket.atom<=previous or k in o.return_ready or memo is None or dep not in memo or memo[dep].args[0] is not dep:raise Invalid('foreign checked return')
                o.return_ready[k]=(ticket.atom,dep);previous=ticket.atom
        return o
