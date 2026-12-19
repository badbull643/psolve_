"""V122 measured same-demand dominance and V183 temporary route deferral.

Only two actual witness worklet prefixes with already checked equality
are compared. No numerical values are evaluated, no assertion that the
aliases' mathematical proof obligations are equivalent. One re-ranking
per worklet preserves the alternate; unseen aliases get a real probe.
"""
from . import base_objects as O,proof_rules as Q,scoped_proof as C
from .equivalence_graph import observed_dominance
from .program_kernel import Invalid


def witness(j):
    if j.kind!='edge':return None
    edge,k=O.need(j.state,'worklet/edge',2)
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    if rule.atom!='exists-intro':return None
    return payload.args[0],k.atom,needs.args


class AliasEvidence:
    def __init__(self,a,m,cap):
        self.a,self.m,self.cap=a,m,cap
        self.rows={};self.deferred=set();self.dropped=0

    def binding(self,e,j,w,k):
        a=self.a;group=e.agenda.groups.get(j.task)
        if group is None:return None
        # Compare identical demand, declared scope, execution policy,
        # current acquisition revisions and matching checked-prefix stage.
        return a.call('grammar/alias-demand',j.task,e.agenda.policy,
                      a.atom(group.revision),a.atom(e.revision()),a.atom(k))

    def observe(self,e,j):
        w=witness(j)
        if w is None:return
        alias,k,needs=w;a=self.a;m=self.m
        # No comparisons or useless profiles for unproved aliases.
        if alias not in e.equivalence.ids or j.spent<=0:return
        demand=self.binding(e,j,alias,k)
        if demand is None:return
        m.pay('alias_observation')
        size=0
        for _,part in Q.sites(alias):m.pay('alias_size_site');size+=1
        # Required inputs are the exact declared context assumptions;
        # checked reach is actual exact prerequisite tasks, not values,
        # estimated speed, or a claim of complete proof reach.
        assumptions,_=C.parts(a,e.tasks.context(j.task))
        reached=tuple(t for t in needs[:k] if t in e.tasks.memo)
        if len(reached)!=k:return
        profile=a.call('evidence/alias-profile',alias,demand,a.atom(size),
                       a.atom(j.spent),a.seq(*assumptions),a.seq(*reached))
        row=a.call('evidence/witness-prefix',j.key,j.state,profile)
        key=(j.key,demand)
        if key not in self.rows and len(self.rows)>=self.cap:
            self.dropped+=1;return
        self.rows[key]=row

    def consider(self,e,j):
        w=witness(j)
        if w is None or j.key in self.deferred:return None
        alias,k,_=w
        if alias not in e.equivalence.ids:return None
        demand=self.binding(e,j,alias,k)
        if demand is None:return None
        row=self.rows.get((j.key,demand))
        if row is None:return None  # protected real first probe
        current=row.args[2]
        # Only compare the latest matching-prefix record for a real
        # different alias, from the same exact demand and revision.
        for (other,scope),record in self.rows.items():
            self.m.pay('alias_profile_scan')
            if other is j.key or scope is not demand:continue
            prior=record.args[2]
            if prior.args[0] is alias:continue
            proposal=observed_dominance(self.a,self.m,e.equivalence,prior,current)
            if proposal is not None:
                # A bounded re-ranking is not pruning or an acceleration
                # claim. The actual scheduler must have another ready job.
                self.m.pay('alias_ready_check',1+len(e.agenda.queue))
                others=[p for p,t,key in e.agenda.queue if key in e.agenda.jobs and
                        e.agenda.jobs[key].status=='ready' and e.agenda.jobs[key].ticket==t]
                if not others:return None
                self.deferred.add(j.key);j.priority=max(j.priority,min(others)+1+(e.agenda.bias_credit if j.kind==e.agenda.bias_kind else 0))
                return self.a.call('evidence/alias-deferral',record,row,proposal)
        return None

    def snapshot(self):
        a=self.a
        return a.call('grammar/alias-evidence',a.seq(*self.rows.values()),
                      a.seq(*sorted(self.deferred,key=lambda j:j.args[0].atom)),a.atom(self.dropped))

    @classmethod
    def restore(cls,a,m,cap,s):
        rows,deferred,dropped=O.need(s,'grammar/alias-evidence',3)
        o=cls(a,m,cap)
        if rows.kind!='tuple' or deferred.kind!='tuple' or len(rows.args)>cap or len(deferred.args)>cap or len(set(deferred.args))!=len(deferred.args) or type(dropped.atom) is not int or dropped.atom<0:
            raise Invalid('alias evidence shape')
        for row in rows.args:
            job,state,profile=O.need(row,'evidence/witness-prefix',3)
            kid,=O.need(job,'worklet/id',1)
            edge,k=O.need(state,'worklet/edge',2)
            r,p,needs=O.need(edge,'agenda/edge',3)
            alias,demand,size,work,assumptions,reach=O.need(profile,'evidence/alias-profile',6)
            task,policy,rev,now,stage=O.need(demand,'grammar/alias-demand',5)
            O.need(task,'task/prove',2)
            if r.atom!='exists-intro' or p.args!=(alias,) or k.atom!=stage.atom or type(stage.atom) is not int or not 0<=stage.atom<=len(needs.args) or reach.args!=needs.args[:stage.atom] or assumptions.args!=C.parts(a,task.args[1])[0] or any(type(z.atom) is not int or z.atom<0 for z in (kid,rev,now,size,work)):
                raise Invalid('alias prefix binding')
            key=(job,demand)
            if key in o.rows:raise Invalid('duplicate alias prefix')
            o.rows[key]=row
        observed_jobs={j for j,_ in o.rows}
        for j in deferred.args:
            O.need(j,'worklet/id',1)
            if j not in observed_jobs:raise Invalid('deferral without observed prefix')
        o.deferred=set(deferred.args);o.dropped=dropped.atom
        return o
