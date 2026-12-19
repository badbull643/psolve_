"""V169/V182/N182: paid decision relevance and conditional acquisition economics.

The guard observes exact B proof demand and existing worklet slices, not
mathematical values. Historic cost is a spending ceiling, not expected future
saving. A matched contrast only suppresses a duplicate on exact full prefix.
"""
from . import base_objects as O,learned_dispatch as V,scoped_proof as C,meta_portfolio as MP
from .program_kernel import Invalid

MAX_MENUS=16

def scope_parts(a,scope,cat):
    task,plans,offers,policy=O.need(scope,'economy/menu',4)
    _,ctx=O.need(task,'task/prove',2)
    if ctx is not C.empty(a) or any(x.kind!='tuple' for x in (plans,offers)) or not 1<=len(offers.args)<=2:
        raise Invalid('foreign economic menu')
    MP.M.policy_parts(a,policy)
    sources=set(cat.args[0].args[0].args)
    if len(set(offers.args))!=len(offers.args) or any(e not in sources for e in offers.args):
        raise Invalid('foreign economic offer')
    if any(r.op!='definition/capability' for r in plans.args):
        raise Invalid('foreign resident menu')
    routes=set()
    for e in offers.args:
        r,*_=O.need(e,'definition/program-origin',4)
        if r in plans.args or not V.compatible(a,r.args[1],task.args[0]):raise Invalid('incompatible economic offer')
        try:
            env=V.match(a,r.args[1],task.args[0],V.match(a,V.expr(a,'$task'),task.args[0],a.call('logic/empty')))
        except V.Mismatch as ex:raise Invalid('unbound economic offer') from ex
        route=(r.args[2],env,r.args[3])
        if route in routes:raise Invalid('identical economic route')
        routes.add(route)
    return task,offers

def observation_parts(a,row,cat):
    scope,key,slices,total=O.need(row,'economy/observation',4)
    task,_=scope_parts(a,scope,cat);O.need(key,'worklet/id',1)
    if slices.kind!='tuple' or not slices.args or len(set(slices.args))!=len(slices.args):raise Invalid('foreign direct evidence')
    paid=0;last={}
    for r in slices.args:
        policy,j,q,lane,kind,delta,spent,status=O.need(r,'evidence/worklet-slice',8)
        if policy is not scope.args[3] or q is not task or lane.atom not in ('primitive','context') or kind.atom not in ('producer','edge'):
            raise Invalid('foreign direct slice')
        O.need(j,'worklet/id',1)
        if any(type(x.atom) is not int or x.atom<0 for x in (delta,spent)) or spent.atom<delta.atom or (j in last and spent.atom<last[j]+delta.atom):
            raise Invalid('foreign direct cost')
        last[j]=spent.atom;paid+=delta.atom
    if type(total.atom) is not int or total.atom!=paid:raise Invalid('economic cost mismatch')
    return scope,paid,len(slices.args)

def allocation(credit,observations,arms,remaining):
    # Allocation covers arm-local work including wire transport; coordinator
    # exports/replay/measurement consume original ledger in addition. Keep at least 2/3 of remaining
    # branch budget outside the local reservation.
    if observations<2 or arms not in (2,4):return 0
    quota=min(MP.MAX_TRIAL,credit//(3*arms),remaining//(3*arms))
    return quota if quota>=MP.MIN_TRIAL else 0


def matching_history(a,history,cat,scope):
    out=[]
    for i,r in enumerate(history):
        if r.args[0].args[0].atom!='validate' or r.args[0].args[2].atom!='candidate' or r.args[6] is not cat:continue
        for sample in r.args[10].args:
            if sample.op=='economy/observation' and sample.args[0] is scope:
                out.append(a.call('economy/prior',a.atom(i),sample))
    return tuple(out)

def reservation_parts(a,res,cat,t=None,history=None):
    sample,prior,quota,remaining,start=O.need(res,'economy/reservation',5)
    scope,credit,n=observation_parts(a,sample,cat);task,offers=scope_parts(a,scope,cat)
    if prior.kind!='tuple' or any(type(v.atom) is not int or v.atom<0 for v in (quota,remaining,start)):
        raise Invalid('foreign economic reservation')
    seen=set()
    for row in prior.args:
        i,p=O.need(row,'economy/prior',2)
        k,c,kcount=observation_parts(a,p,cat)
        if k is not scope or type(i.atom) is not int or i.atom<0 or i.atom in seen:raise Invalid('foreign prior reservation')
        seen.add(i.atom);credit+=c;n+=kcount
    if history is not None and prior.args!=matching_history(a,history,cat,scope):raise Invalid('foreign prior observation custody')
    if quota.atom==0 or quota.atom!=allocation(credit,n,1<<len(offers.args),remaining.atom):
        raise Invalid('unfunded economic reservation')
    if t is not None:
        root,snap,key,demand,src,horizon,cap=MP.parts(a,t)
        if demand is not task or src!=offers.args or cap!=quota.atom or sample.args[1] is not key:
            raise Invalid('foreign reserved contrast')
        if snap.args[5].args[4] is not scope.args[3]:raise Invalid('foreign reserved policy')
    return start.atom

def payoff(p,cost):
    """Only comparable checked original roots yield a conditional saving."""
    t,rows,chosen,reason=p.args
    if chosen.atom==0:return 0,None
    base=rows.args[0];selected=rows.args[chosen.atom]
    if base.args[2].atom!='certificate_candidate' or selected.args[2].atom!='certificate_candidate':return None,None
    saved=base.args[5].atom+base.args[6].atom-selected.args[5].atom-selected.args[6].atom
    return saved,(cost+saved-1)//saved if saved>0 else None

def contrast_parts(a,row,cat,owner=None,limit=None,m=None,history=None):
    p,cost,saved,uses,reservation=O.need(row,'economy/contrast',5)
    t,rows,chosen,reason=O.need(p,'evidence/portfolio-selection',4)
    root,snap,key,demand,offers,horizon,quota=MP.parts(a,t)
    if owner is not None and root is not owner:raise Invalid('foreign contrast root')
    if any(e not in cat.args[0].args[0].args for e in offers):raise Invalid('foreign contrast origin')
    MP.binding(a,t,p)
    reservation_parts(a,reservation,cat,t,history)
    if type(cost.atom) is not int or cost.atom<sum(r.args[7].atom for r in rows.args) or (limit is not None and cost.atom>limit):
        raise Invalid('foreign contrast price')
    v,n=payoff(p,cost.atom)
    if saved.atom!=v or uses.atom!=n:raise Invalid('foreign contrast payoff')
    if m is not None and MP.report(a,m,t,rows.args) is not p:raise Invalid('unchecked contrast')
    return t,p

def validate_records(a,records,cat,owner,limit,m=None,history=None):
    if records.kind!='tuple' or len(records.args)>MAX_MENUS+1:raise Invalid('economic history cap')
    scopes=set();contrast=False
    for r in records.args:
        if r.op=='economy/observation':
            scope,paid,_=observation_parts(a,r,cat)
            if scope in scopes or paid>limit:raise Invalid('foreign repeated economic observation')
            scopes.add(scope)
        elif r.op=='economy/contrast':
            if contrast:raise Invalid('duplicate economic contrast')
            contrast_parts(a,r,cat,owner,limit,m,history)
            if r.args[4].args[0] not in records.args:raise Invalid('unretained reserved observation')
            contrast=True
        else:raise Invalid('foreign economic record')

class Gate:
    def __init__(self,selector,restoring=False):
        self.q=selector;self.a=selector.a;self.b=selector.b;self.s=selector.s
        self.samples={};self.prior={};self.prior_rows={};self.contrasts={};self.contrast=None;self.start=None;self.reservation=None;self.direct_cursor=0;self.direct_index={}
        cat=selector.record.args[1]
        # Only candidate validation observations may be used prospectively.
        # Cold-arm answers and prior transfer outcomes cannot enter this book.
        for i,r in enumerate(self.s.history):
            if r.args[0].args[0].atom!='validate' or r.args[0].args[2].atom!='candidate' or r.args[6] is not cat:continue
            for row in r.args[10].args:
                if not restoring:self.b.pay('economy_history_index')
                if row.op=='economy/observation':
                    scope,paid,n=observation_parts(self.a,row,cat)
                    x,y=self.prior.get(scope,(0,0));self.prior[scope]=(x+paid,y+n)
                    self.prior_rows.setdefault(scope,[]).append(self.a.call('economy/prior',self.a.atom(i),row))
                elif row.op=='economy/contrast':
                    t,p=contrast_parts(self.a,row,cat,r.args[0].args[1],r.args[4].atom,history=self.s.history[:i])
                    self.contrasts[t]=row
    def outer(self,x):return self.a.unpack(self.b.pack(x))
    def index_direct(self,cursor=None,restoring=False):
        w=self.q.en.agenda
        end=len(w.evidence) if cursor is None else cursor
        if not self.direct_cursor<=end<=len(w.evidence):raise Invalid('foreign direct index cursor')
        if not restoring:self.b.pay('economy_direct_scan',1+end-self.direct_cursor)
        for r in w.evidence[self.direct_cursor:end]:
            if r.args[3].atom in ('primitive','context') and r.args[4].atom in ('producer','edge'):
                self.direct_index.setdefault((r.args[0],r.args[2]),[]).append(r)
        self.direct_cursor=end
    def consider(self):
        q=self.q;en=q.en;b=self.b;a=self.a;w=en.agenda;m=q.m
        if en.meta_attempted or w.bias_kind is not None or self.s.lease or not q.programs or not w.queue:return
        # Inspect only the actual heap head. A stale head is not an
        # opportunity; ordinary dequeue will handle it without gate mutation.
        m.pay('economy_ready_peek')
        _,ticket,key=w.queue[0];j=w.jobs.get(key)
        if j is None or j.status!='ready' or j.ticket!=ticket or j.kind!='producer' or j.lane!='learned' or j.task.op!='task/prove':return
        if en.tasks.context(j.task) is not C.empty(b) or w.groups[j.task].counts.get(j.lane,0)>=w.width:return
        plans,i=O.need(j.state,'worklet/library',2);goal=en.tasks.goal(j.task)
        if plans is b.atom(None):
            if en.learn.candidates(goal):return
            plans=b.seq()
        elif i.atom<len(plans.args):return
        allowed=min(2,en.learn.cap-len(en.learn.entries))
        if allowed<=0:return
        entries=q.byhead.get(goal.op,[])+q.byhead.get(None,[])
        if not entries:return
        offers=[];routes=set()
        for entry in entries:
            m.pay('economy_distinct_offer')
            name=entry.args[0].args[0].atom
            if b.symbol(name) in en.learn.dispatch.names:continue
            r=q.import_b(entry.args[0])
            if not V.compatible(b,r.args[1],goal):continue
            state=en.learn.dispatch.start(goal,r)
            if state is None:continue
            # Exact same instantiated interpreter continuation (except
            # name) gives no separate action contrast. Not semantic
            # equivalence and never suppresses normal learned dispatch.
            route=b.call('economy/route',state.args[0],state.args[2],state.args[3],r.args[3])
            if route in routes:
                m.pay('economy_identical_route');continue
            routes.add(route);offers.append(entry)
            if len(offers)==allowed:break
        if not offers:return
        # Record actual same-task direct work, under the exact current
        # scheduler policy; neither predicted math cost nor solved result.
        self.index_direct()
        m.pay('economy_direct_lookup')
        rows=self.direct_index.get((w.policy,j.task),())
        m.pay('economy_direct_sum',len(rows))
        current=sum(r.args[5].atom for r in rows)
        if not rows or len(self.samples)>=MAX_MENUS:
            en.log(dict(status='economy_gate_declined',reason='no-direct-evidence-or-book-cap',direct_paid=current,offers=len(offers),paid=m.paid));return
        scope=a.call('economy/menu',self.outer(j.task),self.outer(plans),a.seq(*offers),self.outer(w.policy))
        prev=self.samples.get(scope)
        if prev is not None and prev.args[3].atom>=current:
            m.pay('economy_observation_reused')
            en.log(dict(status='economy_gate_declined',reason='unchanged-observed-demand',direct_paid=current,offers=len(offers),paid=m.paid));return
        sample=a.call('economy/observation',scope,self.outer(j.key),self.outer(b.seq(*rows)),a.atom(current))
        self.samples[scope]=sample
        old,n=self.prior.get(scope,(0,0))
        arms=1<<len(offers)
        remaining=m.cap-m.paid
        quota=allocation(current+old,len(rows)+n,arms,remaining)
        if en.expansions+arms+MP.LEASE+8>=self.s.plan.args[2].atom:quota=0
        en.log(dict(status='economy_gate_reserved' if quota else 'economy_gate_declined',
                    reason='observed-work-reservation' if quota else 'insufficient-observed-work-or-reserve',
                    direct_paid=current,prior_paid=old,slices=len(rows),prior_slices=n,offers=len(offers),
                    quota=quota,worklet=j.key.args[0].atom,paid=m.paid))
        if quota:
            self.start=self.s.m.paid
            local=[q.import_b(e) for e in offers]
            remaining=m.cap-m.paid;quota=allocation(current+old,len(rows)+n,arms,remaining)
            if not quota:
                self.start=None
                en.log(dict(status='economy_reservation_unfunded',paid=m.paid));return
            self.reservation=a.call('economy/reservation',sample,a.seq(*self.prior_rows.get(scope,())),a.atom(quota),a.atom(remaining),a.atom(self.start))
            reservation_parts(a,self.reservation,q.record.args[1],history=self.s.history)
            en.begin_portfolio(j.key,local,quota)
    def credit(self):
        if self.reservation is None:raise Invalid('missing economic reservation')
        sample,prior,*_=self.reservation.args
        self.b.pay('economy_budget_check',1+len(prior.args))
        return sample.args[3].atom+sum(r.args[1].args[3].atom for r in prior.args)
    def allow(self,required):
        if self.start is None:return False
        credit=self.credit()
        return required<=credit-(self.s.m.paid-self.start)
    def authorize(self,t):
        if self.reservation is None:raise Invalid('unreserved portfolio task')
        reservation_parts(self.a,self.reservation,self.q.record.args[1],self.outer(t),self.s.history)
        arms=1<<len(t.args[3].args);required=arms*t.args[5].atom
        if not self.allow(required):
            self.abandon('setup exhausted observed credit');return False
        self.q.en.log(dict(status='economy_gate_purchased',quota=t.args[5].atom,arms=arms,paid=self.q.m.paid))
        return True
    def duplicate(self,t):
        if not self.contrasts:return False
        self.b.pay('economy_contrast_lookup')
        found=self.contrasts.get(self.outer(t))
        if found is None:return False
        # This is not a proof result or a transferable policy grant. Avoid
        # repurchasing exact contrast, leave the original path eligible.
        self.cancel()
        self.q.en.log(dict(status='economy_exact_contrast_reused',previous_paid=found.args[1].atom,paid=self.q.m.paid))
        return True
    def cancel(self):self.start=None;self.reservation=None
    def abandon(self,reason):
        if self.start is not None:
            credit=self.credit()
            self.q.en.log(dict(status='economy_acquisition_abandoned',reason=reason,observed_credit=credit,
                              experiment_paid=self.s.m.paid-self.start,paid=self.q.m.paid))
        self.cancel()
    def completed(self,p):
        if self.start is None or self.reservation is None:raise Invalid('unreserved economic experiment')
        outer=self.outer(p)
        reservation_parts(self.a,self.reservation,self.q.record.args[1],outer.args[0],self.s.history)
        credit=self.credit();cost=self.s.m.paid-self.start
        saved,uses=payoff(outer,cost)
        self.contrast=self.a.call('economy/contrast',outer,self.a.atom(cost),self.a.atom(saved),self.a.atom(uses),self.reservation)
        self.cancel()
        self.q.en.log(dict(status='economy_payback_observed',experiment_paid=cost,observed_credit=credit,
                          comparable_saving=saved,conditional_uses=uses,paid=self.q.m.paid))
        return cost<=credit and p.args[3].atom!='incomplete-arms'
    def records(self):return self.a.seq(*self.samples.values(),*((self.contrast,) if self.contrast is not None else ()))
    def snapshot(self):return self.a.call('economy/state',self.records(),self.reservation or self.a.atom(None),self.a.atom(self.direct_cursor))
    def restore(self,state):
        records,reservation,cursor=O.need(state,'economy/state',3)
        if type(cursor.atom) is not int:raise Invalid('foreign direct index cursor')
        self.index_direct(cursor.atom,restoring=True)
        en=self.q.en;cat=self.q.record.args[1]
        validate_records(self.a,records,cat,self.outer(en.root_task),self.s.m.cap,history=self.s.history)
        # Active observations are supported by the original retained slices.
        evidence=set(en.agenda.evidence)
        for row in records.args:
            if row.op=='economy/observation':
                scope=row.args[0]
                for r in row.args[2].args:
                    if self.b.unpack(self.a.pack(r)) not in evidence:raise Invalid('unretained direct observation')
                self.samples[scope]=row
            else:
                if self.b.unpack(self.a.pack(row.args[0])) is not self.q.experiment():raise Invalid('unbound economic contrast')
                self.contrast=row
        if reservation is not self.a.atom(None):
            if en.meta_job is None or self.contrast is not None:raise Invalid('foreign pending acquisition')
            j=en.agenda.jobs[en.meta_job]
            if j.kind!='portfolio-request':raise Invalid('foreign reservation task')
            start=reservation_parts(self.a,reservation,cat,self.outer(j.state.args[0]),self.s.history)
            if start<self.s.branch_start or reservation.args[0] not in records.args:raise Invalid('foreign reservation observation')
            self.start=start;self.reservation=reservation
        elif en.meta_job is not None and en.agenda.jobs[en.meta_job].kind=='portfolio-request':raise Invalid('unreserved acquisition')
