"""Recovered V132/145/182/183 protected, delayed capability portfolios.

Only current-session, already verified exact acquisition origins may be
activated. The original learned producer invokes this controller at its
normal continuation boundary; no task result or mathematical prior.
"""
from . import base_objects as O,learned_dispatch as V,definition_growth as G
from . import scoped_proof as C,meta_portfolio as MP,meta_economics as EC,acquisition_evidence as AE
from .program_kernel import Invalid

PERIOD=8

class Selector:
    def __init__(self,s,record,restoring=False):
        self.s=s;self.a=s.a;self.b=s.b;self.en=s.active;self.m=s.bm
        self.record=record;self.ps,self.gs,self.policy,_=AE.activation_parts(record.args[2])
        self.byhead={};self.programs={};self.grammar_names={};self.observed=[];self.policy_done=False;self.transport={};self.experiment_until=0
        role=s.schedule[s.index].args[0].atom
        self.scores={}
        if role=='transfer':
            for report in s.history:
                assignment=report.args[0]
                if assignment.args[0].atom!='validate' or assignment.args[2].atom!='candidate':continue
                for kind,name,hits,fail,paid in self.a.value(report.args[8]).get('name_observations',[]):
                    z=self.scores.get((kind,name),(0,0,0))
                    self.scores[kind,name]=(z[0]+hits,z[1]+fail,z[2]+paid)
        for e in self.ps.args[0].args:
            if not restoring:self.m.pay('portfolio_origin_index')
            r=e.args[0];name=r.args[0].atom;head=r.args[1]
            self.programs[name]=e
            self.byhead.setdefault(head.args[0].atom if head.op=='logic/app' else None,[]).append(e)
        for e in self.gs.args[0].args:
            if not restoring:self.m.pay('portfolio_origin_index')
            self.grammar_names[e.args[0].atom]=e
        for entries in self.byhead.values():entries.sort(key=lambda e:self.rank('program',e.args[0].args[0].atom))
        self.named_grammar=sorted(self.grammar_names,key=lambda n:self.rank('grammar',n))
        self.economics=EC.Gate(self,restoring) if s.economic_experiments else None
    def rank(self,kind,name):
        hits,fail,paid=self.scores.get((kind,name),(0,0,0))
        # Actual observed checked success, failures and activation cost;
        # no extrapolated proof of dominance or deletion.
        return (-hits,fail,paid,name)
    def import_b(self,x):
        # Exact V207/208 interned DAG transport within this branch: each
        # checked source B reference copied once, immutable and typed.
        self.b.pay('portfolio_transport_lookup')
        if x in self.transport:
            self.b.pay('portfolio_transport_hit');return self.transport[x]
        out=self.b.make(x.kind,tuple(self.import_b(y) for y in x.children),x.atom)
        self.transport[x]=out
        return out
    def observe(self,kind,name,task,before):
        a=self.a;s=self.s;demand=a.unpack(self.b.pack(task));paid=s.m.paid-before
        row=a.call('session/name-activation',a.symbol(kind),a.symbol(name),demand,a.atom(paid))
        self.observed.append(row)
        s.emit('curriculum_name_activated',kind=kind,name=name,demand=a.pack(demand),
               activation_paid=paid,origin_publication=self.record.args[3].atom)
    def program(self,j,plans):
        en=self.en;b=self.b;a=self.a
        if j.task.op!='task/prove' or en.tasks.context(j.task) is not C.empty(b):return None
        goal=en.tasks.goal(j.task)
        existing={r.args[0].atom for r in plans}
        rows=self.byhead.get(goal.op,[])+self.byhead.get(None,[])
        if not rows:return None
        restriction=self.restriction(j)
        for entry in rows:
            if restriction is not None and entry.args[0].args[0].atom not in restriction:continue
            self.m.pay('portfolio_demand_probe')
            r=entry.args[0];name=r.args[0].atom
            if name in existing:continue
            local=self.import_b(r)
            if not V.compatible(b,local.args[1],goal):continue
            # Activated earlier on a different goal or independently learned.
            local_name=b.symbol(name)
            if local_name in en.learn.dispatch.names:
                for active in en.learn.dispatch.index.get(goal.op,[])+en.learn.dispatch.index.get(None,[]):
                    if active.args[0] is local_name:
                        if active is not local:raise Invalid('foreign active program origin')
                        return active
                raise Invalid('foreign active program index')
            if len(en.learn.entries)>=en.learn.cap:
                self.m.pay('portfolio_capacity_deferred');continue
            before=self.s.m.paid
            acquired=self.import_b(entry);rule,e0,e1,key=acquired.args
            en.learn.dispatch.admit(rule);en.learn.entries.append(acquired);en.learn.keys.add(key)
            en.learn.hits[rule.args[0]]=0;en.learn.failures[rule.args[0]]=0;en.learn.validated[rule.args[0]]=set()
            # Carry the already checked exact example for this activated key,
            # not unrelated dormant examples.
            for row in self.ps.args[1].args:
                self.m.pay('portfolio_example_lookup')
                if row.args[0] is entry.args[3]:
                    local=self.import_b(row);en.learn.examples.setdefault(*local.args);break
            self.observe('program',name,j.task,before)
            return rule
        # A bounded direct/subset lease does not permanently remove an offer.
        return False if restriction is not None else None
    def maybe_experiment(self):
        # A checked continuation's bounded opportunity precedes a new
        # optional portfolio trial; the ordinary paid policy is unchanged.
        if self.en.agenda.return_due():return
        if self.economics is not None:return self.economics.consider()
        en=self.en;b=self.b
        if not self.s.portfolio_experiments or en.meta_attempted or en.agenda.bias_kind is not None or self.s.lease:return
        # Only the next actually ready learned producer can request a test.
        self.m.pay('portfolio_opportunity_scan',1+len(en.agenda.jobs))
        ready=[j for j in en.agenda.jobs.values() if j.status=='ready']
        if not ready:return
        j=min(ready,key=lambda j:(en.agenda.rank(j),j.ticket))
        if j.kind!='producer' or j.lane!='learned' or j.task.op!='task/prove' or en.tasks.context(j.task) is not C.empty(b):return
        if en.agenda.groups[j.task].counts.get(j.lane,0)>=en.agenda.width:return
        plans,i=O.need(j.state,'worklet/library',2);goal=en.tasks.goal(j.task)
        if plans is b.atom(None):
            if en.learn.candidates(goal):return
        elif i.atom<len(plans.args):return
        allowed=min(2,en.learn.cap-len(en.learn.entries));offers=[]
        if allowed<=0:return
        for entry in self.byhead.get(goal.op,[])+self.byhead.get(None,[]):
            self.m.pay('portfolio_experiment_offer')
            name=entry.args[0].args[0].atom
            if b.symbol(name) in en.learn.dispatch.names:continue
            if not V.compatible(b,self.import_b(entry.args[0]).args[1],goal):continue
            offers.append(self.import_b(entry))
            if len(offers)==allowed:break
        if not offers:return
        arms=1<<len(offers)
        quota=min(MP.MAX_TRIAL,(self.m.cap-self.m.paid)//(3*arms))
        if quota<MP.MIN_TRIAL:return
        # Leave space for live work after the reserved experiment.
        if en.expansions+arms+MP.LEASE+8>=self.s.plan.args[2].atom:return
        en.begin_portfolio(j.key,offers,quota)
    def experiment(self):
        self.b.pay('portfolio_selection_lookup',1+len(self.en.tasks.memo))
        rows=[r.args[2] for t,r in self.en.tasks.memo.items() if t.op=='task/portfolio']
        if len(rows)>1:raise Invalid('duplicate portfolio experiment')
        return rows[0] if rows else None
    def apply_experiment(self,p):
        if self.experiment() is not p:raise Invalid('unbound portfolio result')
        if self.economics is not None and not self.economics.completed(p):
            self.en.log(dict(status='economy_live_route_retained',reason='incomplete or price exceeded observed credit',paid=self.m.paid));return
        self.experiment_until=self.en.expansions+MP.LEASE
        self.en.log(dict(status='portfolio_lease_applied',mask=p.args[2].atom,until=self.experiment_until,
                         demand=p.args[0].args[2].args[0].atom,paid=self.m.paid))
    def restriction(self,j):
        if not self.experiment_until or self.en.expansions>=self.experiment_until:return None
        p=self.experiment()
        if p is None:raise Invalid('portfolio lease without checked result')
        t=p.args[0]
        if t.args[2] is not j.key:return None
        allowed={e.args[0].args[0].atom for i,e in enumerate(t.args[3].args) if p.args[2].atom&(1<<i)}
        self.en.log(dict(status='portfolio_live_demand',mask=p.args[2].atom,worklet=j.key.args[0].atom,
                         allowed=sorted(allowed),paid=self.m.paid))
        return allowed
    def after_experiment(self,force=False):
        if self.experiment_until and (force or self.en.expansions>=self.experiment_until or self.en.status!='searching'):
            self.en.log(dict(status='portfolio_lease_rollback',reason='bounded demand lease ended',paid=self.m.paid))
            self.experiment_until=0
    def grammar(self,j,cursor):
        g=self.en.growth;b=self.b
        seed=len(g.layers[0])
        if cursor<seed or (cursor-seed)%PERIOD or g.k>g.max_cost:return
        for name in self.named_grammar:
            self.m.pay('portfolio_grammar_probe')
            if name in g.defs:continue
            if len(g.defs)>=24:return
            before=self.s.m.paid;origin=self.import_b(self.grammar_names[name])
            n,body,arity,e0,e1=origin.args;body=b.value(body);types=('N',)*arity.atom
            if G.infer(body,types,{})!='N' or n.atom!=G.name_of(types,'N',body):raise Invalid('foreign activated grammar')
            g.defs[name]=dict(inputs=types,output='N',body=G.expanded(body,{}))
            g.provenance.append(origin);g.ops[name]=len(types);g.used[name]=0
            origin0=self.grammar_names[name]
            for row in self.gs.args[2].args:
                self.m.pay('portfolio_grammar_receipt_lookup')
                if row.args[0] is origin0:g.acquisitions[name]=self.import_b(row);break
            if name not in g.acquisitions:raise Invalid('missing activated grammar receipt')
            g.add_jobs(name);self.observe('grammar',name,j.task,before);return
    def maybe_policy(self):
        en=self.en;s=self.s
        if self.policy_done or self.policy.kind=='atom' or en.expansions<PERIOD or en.expansions%PERIOD or en.meta_attempted or en.agenda.bias_kind is not None:return
        rank=self.policy.args[0];kind=rank.args[0].atom if rank.op=='strategy/priority-credit' else None
        self.m.pay('portfolio_policy_demand',1+len(en.agenda.jobs))
        if not any(j.status=='ready' and j.kind==kind for j in en.agenda.jobs.values()):return
        before=s.m.paid;chosen=self.import_b(self.policy);en.agenda.install(chosen)
        from .meta_policy import HORIZON
        s.lease=HORIZON;self.policy_done=True;self.observe('policy','prior-policy',en.root_task,before)
        s.emit('curriculum_policy_lease',policy=self.b.pack(chosen),lease=s.lease)
    def telemetry(self):
        en=self.en;rows=[]
        for r in self.observed:
            kind,name,_,cost=r.args;k=kind.atom;n=name.atom
            if k=='program':
                hits=sum(v for q,v in en.learn.hits.items() if q.atom==n)
                fail=sum(v for q,v in en.learn.failures.items() if q.atom==n)
            elif k=='grammar':
                hits=sum(v.args[0].args[0].atom==n for v in en.growth.use_evidence.values());fail=0
            else:hits=fail=0
            rows.append((k,n,hits,fail,cost.atom))
        return rows
    def snapshot(self):
        state=self.a.call('session/selective-activation',self.record,self.a.seq(*self.observed),self.a.atom(self.policy_done),self.a.seq(*self.transport))
        if self.s.portfolio_experiments:state=self.a.call('session/experimental-selector',state,self.a.atom(self.experiment_until))
        if self.economics is not None:state=self.a.call('session/economic-selector',state,self.economics.snapshot())
        return state
    def restore_checked(self,state):
        economic=None
        if self.economics is not None:state,economic=O.need(state,'session/economic-selector',2)
        if self.s.portfolio_experiments:
            state,until=O.need(state,'session/experimental-selector',2)
            if type(until.atom) is not int or until.atom<0 or until.atom>self.en.expansions+MP.LEASE:raise Invalid('foreign experiment lease')
            self.experiment_until=until.atom
        record,rows,done,transport=O.need(state,'session/selective-activation',4)
        if record is not self.record or rows.kind!='tuple' or type(done.atom) is not bool:raise Invalid('foreign selective record')
        # Only exact reachable projection nodes may be retained. Rebuild
        # the typed local reference table from the checkpoint's ordered
        # source prefix, not an externally supplied mapping or cache value.
        reachable=set();stack=[self.record.args[2]]
        while stack:
            x=stack.pop()
            if x in reachable:continue
            reachable.add(x);stack.extend(x.children)
        if transport.kind!='tuple' or len(set(transport.args))!=len(transport.args) or any(x not in reachable for x in transport.args):raise Invalid('foreign selective transport cache')
        if len(transport.args)>len(reachable):raise Invalid('selective transport cap')
        for x in transport.args:self.import_b(x)
        if tuple(self.transport)!=transport.args:raise Invalid('noncanonical selective transport order')
        seen=set();en=self.en;b=self.b
        for row in rows.args:
            kind,name,demand,cost=O.need(row,'session/name-activation',4);k=kind.atom;n=name.atom
            O.need(demand,'task/prove',2)
            if (k,n) in seen or type(cost.atom) is not int or cost.atom<0:raise Invalid('foreign name observation')
            seen.add((k,n))
            if k=='program':
                if n not in self.programs or self.import_b(self.programs[n]) not in en.learn.entries or demand.args[1] is not C.empty(self.a) or not V.compatible(self.a,self.programs[n].args[0].args[1],demand.args[0]):raise Invalid('unbound activated program')
            elif k=='grammar':
                if n not in self.grammar_names or self.import_b(self.grammar_names[n]) not in en.growth.provenance or demand.args[0].op!='term/exists':raise Invalid('unbound activated grammar')
            elif k=='policy':
                if n!='prior-policy' or self.policy.kind=='atom' or not done.atom or demand is not self.a.unpack(b.pack(en.root_task)):raise Invalid('unbound activated policy')
            else:raise Invalid('foreign activation kind')
        if done.atom!=(('policy','prior-policy') in seen) or self.s.lease and not done.atom:raise Invalid('foreign policy activation state')
        if tuple(self.transport)!=transport.args:raise Invalid('unretained activated transport')
        self.observed=list(rows.args);self.policy_done=done.atom
        # Every tested origin must be exactly the checked session publication.
        ts=[t for t in (*en.tasks.active,*en.tasks.memo) if t.op=='task/portfolio']
        if en.meta_job is not None:
            j=en.agenda.jobs[en.meta_job]
            if j.kind=='portfolio-request' and j.state.args[0] not in ts:ts.append(j.state.args[0])
        if ts and (not self.s.portfolio_experiments or len(ts)!=1):raise Invalid('foreign portfolio experiment')
        for t in ts:
            for e in MP.parts(b,t)[4]:
                name=e.args[0].args[0].atom
                if name not in self.programs or self.transport.get(self.programs[name]) is not e:raise Invalid('foreign experiment source')
        if self.experiment_until and (self.experiment() is None or self.experiment_until<=en.expansions):
            raise Invalid('foreign portfolio lease')
        if self.economics is not None:self.economics.restore(economic)
