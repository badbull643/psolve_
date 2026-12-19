"""CP38: acquired B constructors become checked typed service calls.

Abstraction and recursive composition manipulate constructor descriptions,
not mathematical values, inverse operations or domain elements. Every
fresh service returns B data; the consuming proof edge is independently
checked. The live proof adapter uses the existing numeric syntax type.
"""
from itertools import combinations,permutations
from . import base_objects as O, dependent_build as DB, scoped_proof as C, goal_construction as GD
from .program_kernel import Invalid
from . import construction_revision as RV

MAX_PLANS=64
MAX_DEMANDS=8
MAX_OFFERS=64
MAX_SLOTS=4
MAX_NODES=48
MAX_DEPTH=6

def lift(a,m,body,source,ty):
    """General B projection/constructor code -> typed structural service.

    Every varying leaf is a parameter; only pre-existing application
    heads may remain as literals. Repeated paths share a single input.
    """
    slots=[];count=0
    def go(e,depth):
        nonlocal count
        count+=1;m.pay('compose_lift_node')
        if count>MAX_NODES or depth>=MAX_DEPTH:raise Invalid('constructor lift cap')
        if e.op=='choice/project':
            path,=O.need(e,e.op,1)
            if path.kind!='tuple' or len(path.args)>GD.MAX_DEPTH:raise Invalid('constructor slot path')
            value=GD.at(source,tuple(i.atom for i in path.args))
            DB.typecheck(a,m,ty,value,{})
            if path not in slots:
                if len(slots)>=MAX_SLOTS:raise Invalid('constructor slot cap')
                slots.append(path)
            return a.call('build/input',a.atom(slots.index(path)))
        k,xs=O.need(e,'choice/make',2)
        if k.kind!='symbol' or xs.kind!='tuple':raise Invalid('constructor lift body')
        children=[]
        for i,x in enumerate(xs.args):
            if x.op=='choice/head':
                h,=O.need(x,x.op,1)
                if i!=0 or k.atom!='apply' or h.kind!='symbol':raise Invalid('constructor lift head')
                children.append(a.call('build/literal',h))
            else:children.append(go(x,depth+1))
        return a.call('build/B-make',k,a.seq(*children))
    code=go(body,0)
    if not slots:raise Invalid('constructor lift has no input')
    d=DB.service_definition(a,(ty,)*len(slots),(),code,ty)
    DB.template_shape(a,d)
    values=tuple(GD.at(source,tuple(i.atom for i in path.args)) for path in slots)
    output=DB.resolve(a,m,DB.instantiate(a,code,values,0),(),{})
    DB.typecheck(a,m,ty,output,{})
    return d,a.seq(*slots),output

def callable_origin(a,m,e):
    if e.op not in ('definition/choice-origin','definition/choice-origin-single','definition/choice-origin-composed','definition/choice-origin-induced'):
        raise Invalid('not acquired constructor origin')
    _,program,p,_=O.need(e,e.op,4)
    g,r,payload,_=O.need(p,'proof/step',4)
    guard,b,result_shape=O.need(program,'definition/B-construction',3)
    k,xs=O.need(b,'choice/make',2)
    if k is not a.symbol('tuple') or xs.kind!='tuple' or len(xs.args)!=1 or r is not a.symbol('exists-intro') or payload.kind!='tuple' or len(payload.args)!=1:raise Invalid('constructor return adapter')
    d,slots,value=lift(a,m,xs.args[0],g,a.call('type/numeric-syntax'))
    if not 2<=len(slots.args)<=MAX_SLOTS or value is not payload.args[0]:raise Invalid('constructor source rehearsal')
    return a.call('compose/callable',e,d,slots,xs.args[0])

def catalogue(a,m,entries):
    rows=[];seen=set()
    for e in entries:
        try:row=callable_origin(a,m,e)
        except Invalid:continue
        # Canonical service identity deduplicates identical code, not terms.
        if row.args[1] in seen:continue
        seen.add(row.args[1]);rows.append(row)
    return a.seq(*sorted(rows,key=lambda row:-len(row.args[2].args)))

def trees(a,m,leaves,callables):
    """All proper ordered partitions and acquired call arities compete."""
    m.pay('compose_subrequest')
    if len(leaves)==1:
        yield a.call('compose/leaf',leaves[0]);return
    for row in callables:
        n=len(row.args[2].args)
        if n>len(leaves):continue
        for cuts in combinations(range(1,len(leaves)),n-1):
            edges=(0,*cuts,len(leaves))
            def children(i,prefix):
                if i==n:
                    yield a.call('compose/call',row,a.seq(*prefix));return
                for child in trees(a,m,leaves[edges[i]:edges[i+1]],callables):yield from children(i+1,(*prefix,child))
            yield from children(0,())

def compile_plan(a,m,t,demand,tree,callables,typ=None):
    """Compile call tree to actual ordinary service subrequests/registers.

    The composed service receives only fresh B operands. Its registers
    return independently checked child-service receipts, never proof facts.
    Also reify exactly the flattened projected B code for later learning.
    """
    g,sources,_,_=GD.parts(a,m,demand);paths=tuple(x.args[0] for x in sources)
    typ=typ if typ is not None else a.call('type/numeric-syntax');anchor=a.call('build/input',a.atom(0))
    registers=[];used=set();calls=[];count=0
    def go(x):
        nonlocal count
        count+=1;m.pay('compose_plan_node')
        if count>MAX_NODES:raise Invalid('composition node cap')
        if x.op=='compose/leaf':
            path,=O.need(x,x.op,1)
            if path not in paths or path in used:raise Invalid('composition source reuse')
            used.add(path);i=paths.index(path)
            return a.call('build/input',a.atom(i+1)),a.call('choice/project',path)
        row,children=O.need(x,'compose/call',2)
        if row not in callables.args or children.kind!='tuple' or len(children.args)!=len(row.args[2].args):raise Invalid('foreign composed callable')
        e,definition,slots,source_body=row.args
        rs=tuple(go(c) for c in children.args)
        sig=a.call('type/callable',definition.args[0],definition.args[3])
        step=a.call('build/typed-invoke',anchor,a.call('build/literal',definition),
                    a.call('build/tuple',a.seq(*(r[0] for r in rs))),a.call('build/literal',sig))
        if len(registers)>=DB.MAX_STEPS:raise Invalid('composition register cap')
        i=len(registers);registers.append(step);calls.append(e)
        result=a.call('build/typed-value',a.call('build/ref',a.atom(i)),a.call('build/literal',a.call('type/service-result',sig)))
        def replace(b):
            m.pay('compose_code_node')
            if b.op=='choice/project':
                path,=b.args
                return rs[slots.args.index(path)][1]
            k,xs=O.need(b,'choice/make',2)
            return a.call('choice/make',k,a.seq(*(y if y.op=='choice/head' else replace(y) for y in xs.args)))
        return result,replace(source_body)
    out,code=go(tree)
    if not calls or len(used)<2:raise Invalid('composition requires acquired call')
    definition=DB.service_definition(a,(a.call('type/proof-request'),)+(typ,)*len(paths),registers,out,typ)
    DB.template_shape(a,definition)
    args=(t,*(GD.at(g,tuple(i.atom for i in path.args)) for path in paths))
    task=DB.service_task(a,t,definition,args)
    DB.service_parts(a,task,m,{})
    return a.call('compose/plan',tree,task,code,a.seq(*calls))

def plans(a,m,t,demand,entries,limit=MAX_PLANS):
    if type(limit) is not int or not 1<=limit<=MAX_PLANS:raise Invalid('composition plan cap')
    g,sources,_,_=GD.parts(a,m,demand)
    rows=catalogue(a,m,entries)
    if not rows.args:return a.seq()
    paths=tuple(x.args[0] for x in sources)
    output=[];seen=set()
    for n in range(len(paths),1,-1):
        for group in combinations(paths,n):
            for order in permutations(group):
                for tree in trees(a,m,order,rows.args):
                    try:plan=compile_plan(a,m,t,demand,tree,rows)
                    except Invalid:continue
                    if plan.args[2] in seen:continue
                    seen.add(plan.args[2]);output.append(plan)
                    if len(output)>=limit:return a.seq(*output)
    return a.seq(*output)

def checked_service(a,m,record,task,memo):
    """Validate actual service receipt and its typed checked register vector."""
    t,v,p=O.need(record,'task/result',3)
    if t is not task or memo.get(t) is not record or DB.binding(a,m,t,p,memo) is not v:
        raise Invalid('composition result not checked')
    return O.need(v,'result/checked-service',1)[0]

def portable_service(a,m,r):
    """Reconstruct only the explicit checked service dependency receipts.

    No proof memo is carried to a new live task. Used solely for rehearsal
    of the recorded origin; this receipt tree contains data services only.
    """
    memo={};active=set()
    def go(row,depth):
        if depth>=MAX_DEPTH or row in active or len(memo)>=16:raise Invalid('composition receipt cap')
        t,v,p=O.need(row,'task/result',3)
        if t.op!='task/service':raise Invalid('composition origin non-service dependency')
        if t in memo:
            if memo[t] is not row:raise Invalid('composition duplicate receipt')
            return
        active.add(row)
        bound,children,_=O.need(p,'evidence/checked-construction',3)
        if bound is not t or children.kind!='tuple':raise Invalid('composition evidence binding')
        for child in children.args:go(child,depth+1)
        active.remove(row)
        if DB.binding(a,m,t,p,memo) is not v:raise Invalid('composition service replay')
        memo[t]=row
    go(r,0)
    return memo

def origin_plan(a,m,t,demand,origins,plan,index):
    """Reconstruct original or evidence-triggered recipe admission."""
    if index.op=='compose/revised-index':
        observation,i=O.need(index,index.op,2)
        parent=verify_observation(a,m,observation,t,origins)
        rows=revision_candidates(a,m,t,parent,observation.args[4])
        if type(i.atom) is not int or not 0<=i.atom<len(rows.args) or rows.args[i.atom].args!=(demand,plan):
            raise Invalid('revision recipe not generated')
        return
    GD.verify_proof_demand(a,m,t,demand)
    if type(index.atom) is not int or not 0<=index.atom<MAX_PLANS:raise Invalid('composition cursor')
    prefix=plans(a,m,t,demand,origins.args,index.atom+1)
    if len(prefix.args)!=index.atom+1 or prefix.args[-1] is not plan:raise Invalid('composition recipe not generated')

def verify_observation(a,m,observation,t,origins):
    o,k,prefix,reason,profile=O.need(observation,'compose/observation',5)
    bound,d,os,plan,index,service,key,edge=O.need(o,'compose/offer',8)
    # One local revision from an original offer; a later independently
    # acquired revised constructor can itself be used in subsequent tasks.
    if bound is not t or os is not origins or index.kind!='atom' or reason.kind!='atom' or reason.atom!='all available bounded alternatives exhausted':
        raise Invalid('foreign revision observation')
    origin_plan(a,m,t,d,origins,plan,index)
    _,q,_,_=O.need(plan,'compose/plan',4)
    value=checked_service(a,m,service,q,portable_service(a,m,service))
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    if rule is not a.symbol('exists-intro') or payload is not a.seq(value) or C.checked_premises(a,m,t,rule.atom,payload.args)!=needs.args:
        raise Invalid('revision consumer binding')
    if type(k.atom) is not int or not 0<=k.atom<len(needs.args) or prefix.kind!='tuple' or len(prefix.args)!=k.atom:
        raise Invalid('revision checked prefix')
    for q,row in zip(needs.args,prefix.args):
        r,v,p=O.need(row,'task/result',3)
        if q is not r or v is not C.result_value(a,q):raise Invalid('revision foreign prefix')
        C.replay(a,m,q,p)
    paths=tuple(x.args[0] for x in d.args[1].args)
    if profile is not RV.support_profile(a,m,plan.args[0],paths):raise Invalid('revision support profile')
    # The bounded failure label is an observation, not a proof of falsity.
    return o

def revision_candidates(a,m,t,parent,profile):
    _,d,origins,plan,_,_,_,_=O.need(parent,'compose/offer',8)
    rows=catalogue(a,m,origins.args);typ=a.call('type/numeric-syntax')
    return RV.candidates(a,m,d,plan,rows,typ,trees,lambda v,tree:compile_plan(a,m,t,v,tree,rows,typ),profile=profile)

def use_parts(a,m,use,entries):
    o,r=O.need(use,'compose/use',2)
    t,demand,origins,plan,index,service,key,edge=O.need(o,'compose/offer',8)
    if origins.kind!='tuple' or len(set(origins.args))!=len(origins.args) or any(e not in entries for e in origins.args):raise Invalid('unearned composition origins')
    origin_plan(a,m,t,demand,origins,plan,index)
    _,task,code,calls=O.need(plan,'compose/plan',4)
    memo=portable_service(a,m,service);value=checked_service(a,m,service,task,memo)
    rule,payload,needs=O.need(edge,'agenda/edge',3)
    bound,v,p=O.need(r,'task/result',3)
    if bound is not t or v is not C.result_value(a,t) or rule is not a.symbol('exists-intro') or payload is not a.seq(value) or p.args[1:3]!=edge.args[:2] or C.checked_premises(a,m,t,rule.atom,payload.args)!=needs.args:raise Invalid('composition proof binding')
    C.replay(a,m,t,p)
    return t,code,p

def space_lane(space):return 'compose-revision' if space.op=='compose/revision-space' else 'compose'
def offer_lane(o):return 'compose-revision' if o.args[4].op=='compose/revised-index' else 'compose'

class Book:
    def __init__(self,a,m,enabled=False,revision=False):
        self.a,self.m,self.enabled,self.revision=a,m,enabled,revision
        self.demands={};self.offers={};self.used={};self.retired={};self.revisions={}
    def create(self,t,entries):
        if not self.enabled or not entries or len(self.demands)>=MAX_DEMANDS or t in self.demands:return None
        a,m=self.a,self.m
        try:
            d=GD.proof_demand(a,m,t)
            if d is None:return None
            rows=plans(a,m,t,d,entries)
        except Invalid:return None
        if not rows.args:return None
        space=a.call('compose/space',t,d,a.seq(*entries),rows);self.demands[t]=space;return space
    def valid_space(self,t,space):
        if self.demands.get(t) is space:return True
        if space.op!='compose/revision-space' or len(space.args)!=5:return False
        return any(s is space and s.args[0] is t for s in self.revisions.values())
    def already_offered(self,t,plan):
        self.m.pay('revision_offer_dedup',1+len(self.offers))
        return any(o.args[0] is t and o.args[3].args[2] is plan.args[2] for o in self.offers.values())
    def plan_at(self,space,i):
        row=space.args[3].args[i]
        return row.args[1] if space.op=='compose/revision-space' else row
    def revise(self,j,k,memo,failures):
        return self.revise_key(j.key,k,memo,failures)
    def revise_key(self,key,k,memo,failures):
        if not self.revision or key not in self.offers or key in self.revisions:return None
        a,m=self.a,self.m;o=self.offers[key]
        t,d,origins,plan,index,service,key,edge=o.args
        if index.kind!='atom' or sum(s.args[0] is t for s in self.revisions.values())>=RV.MAX_ROUNDS:return None
        needs=edge.args[2].args;reason=failures.get(needs[k])
        if reason is not a.atom('all available bounded alternatives exhausted') or any(q not in memo for q in needs[:k]):return None
        paths=tuple(x.args[0] for x in d.args[1].args)
        profile=RV.support_profile(a,m,plan.args[0],paths)
        obs=a.call('compose/observation',o,a.atom(k),a.seq(*(memo[q] for q in needs[:k])),reason,profile)
        verify_observation(a,m,obs,t,origins)
        rows=revision_candidates(a,m,t,o,profile)
        if not rows.args:return None
        space=a.call('compose/revision-space',t,d,origins,rows,obs)
        self.revisions[key]=space
        return space
    def offer(self,j,space,plan,i,record,memo):
        a,m=self.a,self.m;t,d,origins,rows=space.args[:4]
        edge,k=O.need(j.state,'worklet/edge',2)
        rule,payload,needs=O.need(edge,'agenda/edge',3)
        value=checked_service(a,m,record,plan.args[1],memo)
        if not self.valid_space(t,space) or type(i) is not int or not 0<=i<len(rows.args) or self.plan_at(space,i) is not plan or j.lane!=space_lane(space) or j.task is not t or k.atom!=0 or j.key in self.offers or len(self.offers)>=MAX_OFFERS or rule is not a.symbol('exists-intro') or payload is not a.seq(value) or needs.args!=C.checked_premises(a,m,t,rule.atom,payload.args):raise Invalid('unbound composed offer')
        index=a.atom(i)
        if space.op=='compose/revision-space':
            d=rows.args[i].args[0];index=a.call('compose/revised-index',space.args[4],index)
        o=a.call('compose/offer',t,d,origins,plan,index,record,j.key,edge);self.offers[j.key]=o;return o
    def consume(self,j,record,memo):
        if j.key not in self.offers:return None
        a,m=self.a,self.m;o=self.offers[j.key];t,d,origins,plan,index,service,key,edge=o.args
        if j.lane!=offer_lane(o) or memo.get(t) is not record or memo.get(plan.args[1]) is not service or record.args[2].args[1:3]!=edge.args[:2] or j.state.args!=(edge,a.atom(len(edge.args[2].args))):raise Invalid('composition not consuming route')
        use=a.call('compose/use',o,record);self.used[key]=use;return use
    def retire(self,j):
        if j.key in self.offers and j.key not in self.used:self.retired[j.key]=self.offers[j.key]
    def has_state(self):return bool(self.demands)
    def snapshot(self):
        a=self.a
        return a.call('library/composed-choice-state',a.seq(*self.demands.values()),a.seq(*self.offers.values()),a.seq(*self.used.values()),a.seq(*self.retired.values()),*((a.seq(*self.revisions.values()),) if self.revisions else ()))
    @classmethod
    def restore(cls,a,m,enabled,s,memo,agenda,entries,revision=False):
        b=cls(a,m,enabled,revision)
        if s is None:return b
        if not enabled:raise Invalid('composition disabled')
        fields=O.need(s,'library/composed-choice-state')
        if len(fields) not in (4,5) or (len(fields)==5 and not revision):raise Invalid('composition revision checkpoint')
        demands,offers,uses,retired=fields[:4]
        revisions=fields[4] if len(fields)==5 else a.seq()
        if any(x.kind!='tuple' for x in (demands,offers,uses,retired)) or len(demands.args)>MAX_DEMANDS or len(offers.args)>MAX_OFFERS:raise Invalid('composition checkpoint cap')
        for space in demands.args:
            t,d,origins,rows=O.need(space,'compose/space',4);GD.verify_proof_demand(a,m,t,d)
            if t in b.demands or origins.kind!='tuple' or len(set(origins.args))!=len(origins.args) or any(e not in entries for e in origins.args) or plans(a,m,t,d,origins.args) is not rows:raise Invalid('foreign composition space')
            b.demands[t]=space
        if revisions.kind!='tuple' or len(revisions.args)>MAX_DEMANDS*RV.MAX_ROUNDS:raise Invalid('revision space cap')
        for space in revisions.args:
            t,d,origins,rows,obs=O.need(space,'compose/revision-space',5)
            base=b.demands.get(t)
            if base is None or base.args[1:3]!=(d,origins):raise Invalid('revision base space')
            parent=verify_observation(a,m,obs,t,origins);key=parent.args[6]
            if key in b.revisions or sum(s.args[0] is t for s in b.revisions.values())>=RV.MAX_ROUNDS or rows is not revision_candidates(a,m,t,parent,obs.args[4]) or not rows.args:raise Invalid('revision generated space')
            if any(memo.get(r.args[0]) is not r for r in obs.args[2].args):raise Invalid('revision prefix not checked in runtime')
            b.revisions[key]=space
        for o in offers.args:
            t,d,origins,plan,i,r,key,edge=O.need(o,'compose/offer',8);space=b.demands.get(t)
            n,=O.need(key,'worklet/id',1);rule,payload,needs=O.need(edge,'agenda/edge',3)
            if i.op=='compose/revised-index':
                obs,nr=O.need(i,i.op,2);rev=b.revisions.get(obs.args[0].args[6])
                admitted=rev is not None and rev.args[4] is obs and rev.args[2] is origins and type(nr.atom) is int and 0<=nr.atom<len(rev.args[3].args) and rev.args[3].args[nr.atom].args==(d,plan)
            else:
                admitted=space is not None and space.args[1:3]==(d,origins) and type(i.atom) is int and 0<=i.atom<len(space.args[3].args) and space.args[3].args[i.atom] is plan
            if not admitted or key in b.offers or type(n.atom) is not int or not 0<=n.atom<agenda.next_id or rule is not a.symbol('exists-intro') or payload is not a.seq(checked_service(a,m,r,plan.args[1],memo)) or needs.args!=C.checked_premises(a,m,t,rule.atom,payload.args):raise Invalid('foreign composition offer')
            b.offers[key]=o
        for u in uses.args:
            o,r=O.need(u,'compose/use',2);key=o.args[6]
            t,_,_=use_parts(a,m,u,entries)
            if b.offers.get(key) is not o or key in b.used or memo.get(t) is not r:raise Invalid('foreign composition use')
            b.used[key]=u
        for o in retired.args:
            key=o.args[6]
            if b.offers.get(key) is not o or key in b.used or key in b.retired:raise Invalid('foreign composition retirement')
            b.retired[key]=o
        for key,space in b.revisions.items():
            if b.retired.get(key) is not space.args[4].args[0]:raise Invalid('revision parent not retired')
        for key,o in b.offers.items():
            j=agenda.jobs.get(key)
            if j is None:
                if key not in b.used and key not in b.retired:raise Invalid('missing composed outcome')
            elif key in b.used or key in b.retired or j.task is not o.args[0] or j.kind!='edge' or j.lane!=offer_lane(o) or j.state.args[0] is not o.args[7]:raise Invalid('foreign composed worklet')
        return b
