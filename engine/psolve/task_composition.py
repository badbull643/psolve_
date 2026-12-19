"""V148 task-fragment names + V150 exact whole-grant guard on V210 B.

Read-only structural alphabet. Names generalize actual checked dependency
read traces, not mathematical functions, claims or finite-domain queries.
V155 exact-reference factoring: distinct arguments are looked up once;
all original positions and the full scoped task identity are preserved.
"""
from . import base_objects as O, base_engine as B, scoped_proof as C
from .program_kernel import Invalid

WINDOW=8
MAX_PROBES=4


def shape(requests):
    # First occurrence is a canonical slot; shared exact B identity, not
    # semantic equality or equality on samples.
    slots={};args=[];indexes=[]
    for t in requests:
        O.need(t,'task/prove',2)
        if t not in slots:slots[t]=len(args);args.append(t)
        indexes.append(slots[t])
    return tuple(indexes),tuple(args)


def template(a,indexes,n):
    return a.call('fragment/template',a.seq(*(a.symbol('task/prove') for _ in range(n))),
                  a.seq(*(a.call('fragment/read-checked',a.call('fragment/arg',a.atom(i))) for i in indexes)))


def expand(a,body,args):
    types,actions=O.need(body,'fragment/template',2)
    if types.kind!='tuple' or actions.kind!='tuple' or not 2<=len(actions.args)<=WINDOW or len(args)!=len(types.args) or len(set(args))!=len(args):
        raise Invalid('fragment arity or factor')
    for typ,t in zip(types.args,args):
        if typ.kind!='symbol' or typ.atom!='task/prove':raise Invalid('fragment input type')
        O.need(t,'task/prove',2)
    out=[];used=[]
    for action in actions.args:
        hole,=O.need(action,'fragment/read-checked',1);i,=O.need(hole,'fragment/arg',1)
        if type(i.atom) is not int or not 0<=i.atom<len(args):raise Invalid('fragment hole')
        if i.atom not in used:used.append(i.atom)
        out.append(args[i.atom])
    if used!=list(range(len(args))):raise Invalid('noncanonical fragment slots')
    return tuple(out)


def checked_record(a,t,r):
    q,v,p=O.need(r,'task/result',3)
    if q is not t or v is not C.result_value(a,t):raise Invalid('foreign checked read')
    C.proof_parts(a,t,p)
    return r


def read_parts(a,row):
    t,r,paid=O.need(row,'evidence/dependency-read',3)
    O.need(t,'task/prove',2);checked_record(a,t,r)
    if type(paid.atom) is not int or paid.atom<=0:raise Invalid('read accounting')
    return t,r,paid.atom


def source_parts(a,row,complete=True):
    job,parent,edge,reads=O.need(row,'evidence/fragment-source',4)
    kid,=O.need(job,'worklet/id',1);O.need(parent,'task/prove',2)
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    if type(kid.atom) is not int or kid.atom<0 or rule.kind!='symbol' or payload.kind!='tuple' or needs.kind!='tuple' or reads.kind!='tuple':
        raise Invalid('fragment source header')
    if not 2<=len(needs.args)<=WINDOW or not 1<=len(reads.args)<=len(needs.args) or (complete and len(reads.args)!=len(needs.args)):
        raise Invalid('fragment source extent')
    ts=[];rs=[];cost=0
    for read in reads.args:
        t,r,p=read_parts(a,read);ts.append(t);rs.append(r);cost+=p
    if tuple(ts)!=needs.args[:len(ts)] or any(t.args[1] is not parent.args[1] for t in ts):
        raise Invalid('source dependency scope')
    return job,parent,edge,tuple(ts),tuple(rs),cost


def definition_parts(a,definition):
    name,left,right=O.need(definition,'fragment/definition',3)
    body,=O.need(name,'fragment/name',1)
    j0,p0,e0,t0,r0,c0=source_parts(a,left);j1,p1,e1,t1,r1,c1=source_parts(a,right)
    s0,x0=shape(t0);s1,x1=shape(t1)
    if j0 is j1 or x0==x1 or s0!=s1 or len(x0)!=len(x1):
        raise Invalid('fragment requires two distinct observed bindings')
    if expand(a,body,x0)!=t0 or expand(a,body,x1)!=t1:
        raise Invalid('fragment expansion differs from source')
    # Canonical first-use slot representation. No literal problem term is
    # embedded in the name, and no free action is executable.
    if body is not template(a,s0,len(x0)):raise Invalid('noncanonical fragment identity')
    return name,body,s0,min(c0,c1)


def request(a,parent,job,edge,k,definition,bindings):
    t=B.req(a,'fuse',parent,job,edge,a.atom(k),definition,a.seq(*bindings));parts(a,t);return t


def parts(a,t):
    parent,job,edge,k,definition,bindings=O.need(t,'task/fuse',6)
    O.need(parent,'task/prove',2);kid,=O.need(job,'worklet/id',1)
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    if type(kid.atom) is not int or kid.atom<0 or rule.kind!='symbol' or payload.kind!='tuple' or needs.kind!='tuple' or bindings.kind!='tuple' or type(k.atom) is not int or k.atom<0:
        raise Invalid('fragment invocation shape')
    name,body,indexes,prior=definition_parts(a,definition)
    expanded=expand(a,body,bindings.args)
    end=k.atom+len(expanded)
    if end>len(needs.args) or expanded!=needs.args[k.atom:end] or any(n.args[1] is not parent.args[1] for n in expanded):
        raise Invalid('fragment does not expand to current dependency slice')
    return parent,job,edge,k.atom,definition,bindings.args,expanded,end,prior


def compute(a,m,t,memo):
    parent,job,edge,k,definition,args,expanded,end,prior=parts(a,t)
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    # Whole-grant validation. Same local proof-rule admission surface.
    # No new search, inference rule or mathematical evaluation.
    m.pay('fragment_guard')
    if C.checked_premises(a,m,parent,rule.atom,payload.args)!=needs.args:
        raise Invalid('fragment foreign admitted edge')
    # The observed source records must still correspond to exact checked
    # memo entries; never accept an episode or grant from a foreign arena.
    for source in definition.args[1:]:
        _,parent0,edge0,ts,rs,_=source_parts(a,source)
        rule0,payload0,needs0=O.need(edge0,'agenda/edge',3)
        if C.checked_premises(a,m,parent0,rule0.atom,payload0.args)!=needs0.args:
            raise Invalid('fragment source edge mismatch')
        for n,r in zip(ts,rs):
            m.pay('fragment_source_lookup')
            if memo.get(n) is not r:raise Invalid('fragment stale origin')
    bound={}
    for q in args:
        m.pay('fragment_factored_lookup');r=memo.get(q)
        if r is None:raise Invalid('fragment unchecked dependency')
        bound[q]=checked_record(a,q,r)
    ordered=tuple(bound[q] for q in expanded)
    return a.call('evidence/fragment-grant',t,a.seq(*ordered))


def binding(a,t,p,memo):
    parent,job,edge,k,definition,args,expanded,end,prior=parts(a,t)
    bound,records=O.need(p,'evidence/fragment-grant',2)
    if bound is not t or records.kind!='tuple' or len(records.args)!=len(expanded):
        raise Invalid('foreign composition grant')
    for q,r in zip(expanded,records.args):
        a.pay('fragment_binding_check')
        if memo.get(q) is not r:raise Invalid('stale composition result')
        checked_record(a,q,r)
    return a.call('result/checked-composition',records)


class Book:
    def __init__(self,a,m,cap):
        self.a,self.m,self.cap=a,m,cap
        self.partials={};self.sources={};self.names={};self.probes={};self.closed=set()
        self.dropped=0

    def discard(self,job):
        if job in self.partials:self.m.pay('fragment_partial_discard');del self.partials[job]

    def observe(self,j,edge,k,record,paid):
        """Only actual atomic solved reads can be source evidence."""
        a=self.a;m=self.m;needs=edge.args[2].args
        if not 2<=len(needs)<=WINDOW:return None
        if k==0:
            if len(self.partials)>=4*self.cap:self.dropped+=1;return None
            rows=()
        else:
            previous=self.partials.get(j.key)
            if previous is None:return None
            if previous.args[:3]!=(j.key,j.task,edge) or len(previous.args[3].args)!=k:
                raise Invalid('noncontiguous fragment source')
            rows=previous.args[3].args
        m.pay('fragment_observation')
        q=needs[k];checked_record(a,q,record)
        read=a.call('evidence/dependency-read',q,record,a.atom(paid))
        episode=a.call('evidence/fragment-source',j.key,j.task,edge,a.seq(*rows,read))
        if k+1<len(needs):
            self.partials[j.key]=episode;return None
        self.partials.pop(j.key,None)
        m.pay('fragment_factor_source',len(needs));key,args=shape(needs)
        if key in self.names:return None
        prior=self.sources.get(key)
        if prior is None:
            if len(self.sources)>=self.cap:self.dropped+=1;return None
            self.sources[key]=episode;return None
        _,_,_,other,_,_=source_parts(a,prior)
        oldkey,oldargs=shape(other)
        if oldargs==args:return None
        body=template(a,key,len(args));definition=a.call('fragment/definition',a.call('fragment/name',body),prior,episode)
        definition_parts(a,definition);self.names[key]=definition
        return definition

    def propose(self,e,j,edge,k):
        if not self.names or e.tasks.count()+WINDOW>=e.tasks.cap:return None
        remaining=edge.args[2].args[k:]
        if not 2<=len(remaining)<=WINDOW:return None
        self.m.pay('fragment_candidate_scan',len(remaining))
        key,args=shape(remaining)
        definition=self.names.get(key)
        if definition is None or key in self.closed:return None
        # Cheap independent eligibility before building the full candidate.
        self.m.pay('fragment_local_eligibility',len(args))
        if not all(q in e.tasks.memo for q in args):return None
        return request(self.a,j.task,j.key,edge,k,definition,args)

    def record(self,t,p,paid):
        a=self.a;parent,job,edge,k,definition,args,expanded,end,prior=parts(a,t)
        key,_=shape(expanded)
        if self.names.get(key) is not definition or key in self.closed or type(paid) is not int or paid<=0:
            raise Invalid('unlicensed fragment probe')
        rows=self.probes.setdefault(key,[])
        if any(r.args[0] is t for r in rows):raise Invalid('duplicate live fragment probe')
        row=a.call('evidence/fragment-probe',t,p,a.atom(paid),a.atom(prior))
        rows.append(row);self.m.pay('fragment_probe_record')
        # Different bindings mean prior work is only an economic warning,
        # not a matched performance bound. The original route is untouched.
        if paid>prior or len(rows)>=MAX_PROBES:self.closed.add(key)
        return row

    def snapshot(self):
        a=self.a
        return a.call('fragment/book',a.seq(*self.partials.values()),a.seq(*self.sources.values()),
            a.seq(*self.names.values()),a.seq(*(r for rows in self.probes.values() for r in rows)),a.atom(self.dropped))

    @classmethod
    def restore(cls,a,m,cap,s,tasks,agenda):
        partials,sources,names,probes,dropped=O.need(s,'fragment/book',5)
        if any(x.kind!='tuple' for x in (partials,sources,names,probes)) or len(partials.args)>4*cap or len(sources.args)>cap or len(names.args)>cap or len(probes.args)>MAX_PROBES*cap or type(dropped.atom) is not int or dropped.atom<0:
            raise Invalid('fragment book limits')
        b=cls(a,m,cap);b.dropped=dropped.atom
        def verify_source(row,complete):
            j,p,e,ts,rs,c=source_parts(a,row,complete)
            rule,payload,needs=O.need(e,'agenda/edge',3)
            if C.checked_premises(a,m,p,rule.atom,payload.args)!=needs.args:
                raise Invalid('checkpoint fragment source edge')
            if any(tasks.memo.get(q) is not r for q,r in zip(ts,rs)):
                raise Invalid('fragment source not in checked memo')
            return j,p,e,ts,rs,c
        for row in partials.args:
            j,p,e,ts,rs,c=verify_source(row,False)
            job=agenda.jobs.get(j)
            if j in b.partials or job is None or job.kind!='edge' or job.task is not p or job.state.args[0] is not e or job.state.args[1].atom!=len(ts) or len(ts)>=len(e.args[2].args):
                raise Invalid('foreign partial source')
            b.partials[j]=row
        for row in sources.args:
            _,_,_,ts,_,_=verify_source(row,True);key,_=shape(ts)
            if key in b.sources:raise Invalid('duplicate fragment source')
            b.sources[key]=row
        for definition in names.args:
            _,_,key,_=definition_parts(a,definition)
            if key in b.names or b.sources.get(key) is not definition.args[1]:raise Invalid('foreign fragment name')
            verify_source(definition.args[2],True);b.names[key]=definition
        for row in probes.args:
            t,p,paid,prior=O.need(row,'evidence/fragment-probe',4)
            _,_,_,_,definition,args,expanded,end,baseline=parts(a,t)
            key,_=shape(expanded)
            if b.names.get(key) is not definition or key in b.closed or prior.atom!=baseline or type(paid.atom) is not int or paid.atom<=0 or t not in tasks.memo or tasks.memo[t].args[2] is not p:
                raise Invalid('foreign fragment probe')
            if compute(a,m,t,tasks.memo) is not p:raise Invalid('checkpoint fragment grant replay')
            binding(a,t,p,tasks.memo)
            rs=b.probes.setdefault(key,[])
            if any(r.args[0] is t for r in rs):raise Invalid('duplicate fragment probe')
            rs.append(row)
            if paid.atom>baseline or len(rs)>=MAX_PROBES:b.closed.add(key)
        committed={row.args[0] for rows in b.probes.values() for row in rows}
        if committed!={t for t in tasks.memo if t.op=='task/fuse'}:
            raise Invalid('unrecorded composition settlement')
        return b
