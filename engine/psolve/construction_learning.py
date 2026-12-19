"""CP36: checked dataflow induction for constructed B results.

V208 joint-vector projection (induce_core) and V210 B constructors.  A
construction is executable syntax, not a solver, trusted host or theorem.
The live adapter records the chosen payload of a successful inference;
the ordinary proof checker remains responsible for every premise.
"""
from collections import deque
from . import base_objects as O, proof_rules as Q, scoped_proof as C
from .program_kernel import Invalid
from . import goal_construction as GD, construction_composition as CO

MAX_NODES=192
MAX_DEPTH=16
MAX_EXAMPLES=16
MAX_NAMES=8
MAX_OFFERS=64
KINDS=('atom','symbol','apply','tuple','list','set','record','pair')


def shape(a,m,x):
    """Rigid constructor spine, typed atom leaves; no task-valued literals."""
    count=0
    def go(u,depth):
        nonlocal count
        m.pay('choice_shape');count+=1
        if count>MAX_NODES or depth>MAX_DEPTH:raise Invalid('construction shape bound')
        if u.kind=='atom':return a.call('choice/atom-type',a.symbol(type(u.atom).__name__))
        if u.kind=='symbol':return a.call('choice/symbol',u)
        return a.call('choice/shape',a.symbol(u.kind),a.seq(*(go(y,depth+1) for y in u.children)))
    return go(x,0)


def paths(a,m,left,right):
    """Aligned B-child vectors, including application heads. No carrier walk."""
    q=deque([(left,right,())]);out={};seen=set()
    while q:
        x,y,path=q.popleft();m.pay('choice_input_vector')
        if (x,y) in seen:continue
        seen.add((x,y))
        if len(seen)>MAX_NODES or len(path)>MAX_DEPTH:raise Invalid('construction input bound')
        out[x,y]=path
        if x.kind==y.kind and len(x.children)==len(y.children):
            for i,(u,v) in enumerate(zip(x.children,y.children)):
                q.append((u,v,(*path,i)))
    return out


def execute(a,m,program,source):
    guard,body,result_shape=O.need(program,'definition/B-construction',3)
    if shape(a,m,source) is not guard:raise Invalid('construction input shape')
    count=0
    def go(e,depth):
        nonlocal count
        m.pay('choice_execute');count+=1
        if count>MAX_NODES or depth>MAX_DEPTH:raise Invalid('construction executable bound')
        if e.op=='choice/project':
            indices,=O.need(e,e.op,1)
            if indices.kind!='tuple' or len(indices.args)>MAX_DEPTH:raise Invalid('construction path')
            u=source
            for ix in indices.args:
                m.pay('choice_project');i=ix.atom
                if type(i) is not int or not 0<=i<len(u.children):raise Invalid('construction path')
                u=u.children[i]
            return u
        if e.op=='choice/occurrence-count':
            from . import occurrence_interfaces as OI
            rep,=O.need(e,e.op,1)
            return OI.resolve_count(a,m,source,rep)
        if e.op=='choice/hyper-fold':
            from . import hypergraph_interfaces as HI
            return HI.resolve(a,m,source,e)
        if e.op=='choice/pcall':
            from . import proof_composition as PC
            return go(PC.check_target(a,m,source,e),depth+1)
        if e.op=='choice/view':
            from . import structural_views as SV
            return SV.resolve(a,m,source,e)
        if e.op=='choice/hyper-program':
            from . import hypergraph_programs as GP
            return GP.resolve(a,m,source,e)
        if e.op=='choice/make':
            k,children=O.need(e,e.op,2)
            if k.kind!='symbol' or k.atom not in KINDS[2:] or children.kind!='tuple':raise Invalid('construction operator')
            xs=[]
            for i,r in enumerate(children.args):
                if r.op=='choice/head':
                    s,=O.need(r,r.op,1)
                    if i!=0 or k.atom!='apply' or s.kind!='symbol':raise Invalid('construction literal head')
                    xs.append(s)
                else:xs.append(go(r,depth+1))
            return a.make(k.atom,tuple(xs))
        raise Invalid('unknown construction instruction')
    output=go(body,0)
    if shape(a,m,output) is not result_shape:raise Invalid('construction output shape')
    return output


def derive(a,m,x,y,u,v):
    """Induce one executable from distinct aligned input/output pairs.

    The only fixed leaves allowed in a body are observed application heads.
    All other data must be projected from the new input; agreeing on two
    examples is not a universal correctness claim.
    """
    if x is y or u is v:raise Invalid('construction needs distinct episodes')
    g=shape(a,m,x);out=shape(a,m,u)
    if shape(a,m,y) is not g or shape(a,m,v) is not out:raise Invalid('unaligned construction episodes')
    routes=paths(a,m,x,y);count=0
    def go(l,r,depth):
        nonlocal count
        m.pay('choice_induce');count+=1
        if count>MAX_NODES or depth>MAX_DEPTH:raise Invalid('construction induction bound')
        path=routes.get((l,r))
        if path is not None:return a.call('choice/project',a.datum(path))
        if l.kind!=r.kind or l.kind not in KINDS[2:] or len(l.children)!=len(r.children):
            raise Invalid('unexplained construction data')
        children=[]
        for i,(p,q) in enumerate(zip(l.children,r.children)):
            if l.kind=='apply' and i==0 and p is q and p.kind=='symbol' and (p,q) not in routes:
                children.append(a.call('choice/head',p))
            else:children.append(go(p,q,depth+1))
        return a.call('choice/make',a.symbol(l.kind),a.seq(*children))
    program=a.call('definition/B-construction',g,go(u,v,0),out)
    if execute(a,m,program,x) is not u or execute(a,m,program,y) is not v:raise Invalid('construction rehearsal mismatch')
    return program


def source(a,m,p,replay=True):
    g,r,payload,children=O.need(p,'proof/step',4)
    # This adapter selects a proof's actual explicit nonlocal choice.
    # Neither the host nor this adapter generates a mathematical answer.
    if r is not a.symbol('exists-intro') or payload.kind!='tuple' or len(payload.args)!=1:raise Invalid('not an observed construction choice')
    if replay:Q.replay(a,m,g,p)
    return g,r,payload


def origin(a,m,p,q):
    x,r,u=source(a,m,p);y,s,v=source(a,m,q)
    if r is not s:raise Invalid('construction choice interface')
    return a.call('definition/choice-origin',r,derive(a,m,x,y,u,v),p,q)


def single_origin(a,m,p,use):
    """A winning demand-local executable is a one-episode hypothesis."""
    g,r,payload=source(a,m,p)
    t,code,proof=GD.use_parts(a,m,use)
    if proof is not p or t is not C.task(a,g):raise Invalid('foreign single construction source')
    program=a.call('definition/B-construction',shape(a,m,g),GD.wrap(a,code),shape(a,m,payload))
    if execute(a,m,program,g) is not payload:raise Invalid('single construction rehearsal')
    return a.call('definition/choice-origin-single',r,program,p,use)


def composed_origin(a,m,p,use,entries):
    g,r,payload=source(a,m,p)
    t,code,proof=CO.use_parts(a,m,use,entries)
    if proof is not p or t is not C.task(a,g):raise Invalid('foreign composed construction source')
    program=a.call('definition/B-construction',shape(a,m,g),GD.wrap(a,code),shape(a,m,payload))
    if execute(a,m,program,g) is not payload:raise Invalid('composed construction rehearsal')
    return a.call('definition/choice-origin-composed',r,program,p,use)


def induced_origin(a,m,p,use,examples,prior,bundles):
    from . import induced_interfaces as IF, durable_fragments as DF
    inherited,receipt=O.need(use,'induction/use',2)
    ix,ie=catalogue_parts(inherited);ib=DF.catalogue_bundles(inherited)
    if not ib or tuple(examples[:len(ix)])!=ix or tuple(prior[:len(ie)])!=ie or tuple(bundles[:len(ib)])!=ib:
        raise Invalid('induction foreign prior catalogue')
    g,r,payload=source(a,m,p)
    plan,receipts,proof=O.need(receipt,'induction/execution',3)
    t=C.task(a,g)
    if proof is not p or plan.args[0] is not t or plan not in IF.plans(a,m,t,inherited).args or IF.execute(a,m,t,inherited,plan) is not receipt:
        raise Invalid('induction unconsumed proof receipt')
    code=plan.args[2]
    program=a.call('definition/B-construction',shape(a,m,g),GD.wrap(a,code),shape(a,m,payload))
    if execute(a,m,program,g) is not payload:raise Invalid('induction construction rehearsal')
    return a.call('definition/choice-origin-induced',r,program,p,use)


def graph_origin(a,m,p,use,examples,prior,bundles):
    from . import graph_interfaces as GI, durable_fragments as DF
    inherited,receipt=O.need(use,'graph/use',2)
    ix,ie=catalogue_parts(inherited);ib=DF.catalogue_bundles(inherited)
    if not ie or tuple(examples[:len(ix)])!=ix or tuple(prior[:len(ie)])!=ie or tuple(bundles[:len(ib)])!=ib:
        raise Invalid('graph foreign prior catalogue')
    g,r,payload=source(a,m,p)
    plan,returns,proof=O.need(receipt,'graph/execution',3)
    t=C.task(a,g)
    if proof is not p or plan.args[0] is not t or GI.execute(a,m,t,inherited,plan) is not receipt:
        raise Invalid('graph unconsumed proof receipt')
    code=plan.args[3]
    program=a.call('definition/B-construction',shape(a,m,g),GD.wrap(a,code),shape(a,m,payload))
    if execute(a,m,program,g) is not payload:raise Invalid('graph construction rehearsal')
    return a.call('definition/choice-origin-graph',r,program,p,use)


def cut_origin(a,m,p,use,examples,prior,bundles):
    from . import cut_interfaces as CI,durable_fragments as DF
    inherited,receipt=O.need(use,'cut/use',2)
    ix,ie=catalogue_parts(inherited);ib=DF.catalogue_bundles(inherited)
    if not ie or tuple(examples[:len(ix)])!=ix or tuple(prior[:len(ie)])!=ie or tuple(bundles[:len(ib)])!=ib:
        raise Invalid('cut foreign prior catalogue')
    g,r,payload=source(a,m,p)
    plan,returns,proof=O.need(receipt,'cut/execution',3)
    t=C.task(a,g)
    if proof is not p or plan.args[0] is not t or type(plan.args[7].atom) is not bool or CI.execute(a,m,t,inherited,plan) is not receipt:
        raise Invalid('cut unconsumed proof receipt')
    program=a.call('definition/B-construction',shape(a,m,g),GD.wrap(a,plan.args[2]),shape(a,m,payload))
    if execute(a,m,program,g) is not payload:raise Invalid('cut construction rehearsal')
    return a.call('definition/choice-origin-cut',r,program,p,use)

def occurrence_origin(a,m,p,use,examples,prior,bundles):
    from . import occurrence_interfaces as OI,durable_fragments as DF
    inherited,receipt=O.need(use,'occurrence/use',2)
    ix,ie=catalogue_parts(inherited);ib=DF.catalogue_bundles(inherited)
    if tuple(examples[:len(ix)])!=ix or tuple(prior[:len(ie)])!=ie or tuple(bundles[:len(ib)])!=ib:
        raise Invalid('occurrence foreign prior catalogue')
    g,r,payload=source(a,m,p)
    t,f,proof,recipe=O.need(receipt,'occurrence/execution',4)
    if t is not C.task(a,g) or proof is not p or OI.execute(a,m,inherited,receipt) is not p:
        raise Invalid('occurrence unconsumed proof receipt')
    program=a.call('definition/B-construction',shape(a,m,g),GD.wrap(a,recipe.args[0]),shape(a,m,payload))
    if execute(a,m,program,g) is not payload:raise Invalid('occurrence construction rehearsal')
    return a.call('definition/choice-origin-occurrence',r,program,p,use)

def check_occurrence_mode(entries,enabled,counts,hyper=False,batch=False,programs=False,reuse=False,composition=False,learning=False,economics=False,feedback=False,capabilities=False,capability_composition=False,parameterized=False,proof_composition=False,views=False,view_learning=False):
    from . import occurrence_interfaces as OI
    for e in entries:
        if e.op=='definition/choice-origin-occurrence':
            f=e.args[3].args[1].args[1]
            if OI.is_view(f) and (not views or OI.view_learning(f)!=view_learning):raise Invalid('foreign structural view origin mode')
        if e.op=='definition/choice-origin-occurrence' and (not enabled or OI.mode(e.args[3].args[1].args[1])!=(counts,hyper,batch) or OI.program_mode(e.args[3].args[1].args[1])!= (programs,reuse) or OI.composition_mode(e.args[3].args[1].args[1])!=composition or OI.subprogram_mode(e.args[3].args[1].args[1])!=learning or OI.economic_mode(e.args[3].args[1].args[1])!=(economics,feedback) or OI.capability_mode(e.args[3].args[1].args[1])!=capabilities or OI.capability_composition_mode(e.args[3].args[1].args[1])!=capability_composition or OI.parameterized_mode(e.args[3].args[1].args[1])!=parameterized or OI.proof_composition_mode(e.args[3].args[1].args[1])!=proof_composition):
            raise Invalid('foreign occurrence origin mode')

def check_cut_mode(entries,cut,wide):
    for e in entries:
        if e.op=='definition/choice-origin-cut' and (not cut or (e.args[3].args[1].args[0].args[7].atom and not wide)):
            raise Invalid('foreign cut origin mode')

def catalogue_parts(c):
    fields=O.need(c,'session/choices')
    if len(fields) not in (2,3):raise Invalid('choice catalogue arity')
    examples,entries=fields[:2]
    if len(fields)==3:
        from . import durable_fragments as DF
        DF.catalogue_bundles(c)
    if examples.kind!='tuple' or entries.kind!='tuple' or len(examples.args)>MAX_EXAMPLES or len(entries.args)>MAX_NAMES:
        raise Invalid('construction catalogue bound')
    return examples.args,entries.args


def empty(a):return a.call('session/choices',a.seq(),a.seq())


def verify_catalogue(a,m,c,cap):
    examples,entries=catalogue_parts(c)
    if len(entries)>min(cap,MAX_NAMES) or len(set(examples))!=len(examples):raise Invalid('duplicate construction examples')
    for p in examples:source(a,m,p)
    if len({p.args[0] for p in examples})!=len(examples):raise Invalid('duplicate construction source goals')
    names=set();prior=[]
    from . import durable_fragments as DF
    bundles=DF.catalogue_bundles(c)
    for e in entries:
        if e.op not in ('definition/choice-origin','definition/choice-origin-single','definition/choice-origin-composed','definition/choice-origin-induced','definition/choice-origin-graph','definition/choice-origin-cut','definition/choice-origin-occurrence'):raise Invalid('foreign choice origin')
        rule,program,p,q=O.need(e,e.op,4)
        if (rule,program) in names or p not in examples:raise Invalid('unrehearsed construction origin')
        if e.op=='definition/choice-origin':
            if q not in examples or examples.index(p)>=examples.index(q) or origin(a,m,p,q) is not e:raise Invalid('unrehearsed construction origin')
        elif e.op=='definition/choice-origin-single':
            if single_origin(a,m,p,q) is not e:raise Invalid('unrehearsed single construction origin')
        elif e.op=='definition/choice-origin-induced':
            if induced_origin(a,m,p,q,examples[:examples.index(p)],prior,bundles) is not e:raise Invalid('unrehearsed induced construction origin')
        elif e.op=='definition/choice-origin-graph':
            if graph_origin(a,m,p,q,examples[:examples.index(p)],prior,bundles) is not e:raise Invalid('unrehearsed graph construction origin')
        elif e.op=='definition/choice-origin-cut':
            if cut_origin(a,m,p,q,examples[:examples.index(p)],prior,bundles) is not e:raise Invalid('unrehearsed cut construction origin')
        elif e.op=='definition/choice-origin-occurrence':
            if occurrence_origin(a,m,p,q,examples[:examples.index(p)],prior,bundles) is not e:raise Invalid('unrehearsed occurrence origin')
        elif composed_origin(a,m,p,q,prior) is not e:raise Invalid('unrehearsed composed construction origin')
        names.add((rule,program));prior.append(e)
    if len(c.args)==3:
        from . import durable_fragments as DF
        DF.verify_bundles(a,m,entries,DF.catalogue_bundles(c))
    return examples,entries


class Book:
    def __init__(self,a,m,cap,enabled=False,durable=False,induced=False,graph=False,cut=False,cut_wide=False,occurrence=False,occurrence_counts=False,hyper=False,batch=False,programs=False,reuse=False,composition=False,learning=False,economics=False,feedback=False,capabilities=False,capability_composition=False,parameterized=False,proof_composition=False,views=False,view_learning=False):
        self.a,self.m,self.cap,self.enabled=a,m,min(cap,MAX_NAMES),enabled
        self.inherited=empty(a);self.examples=[];self.entries=[];self.durable=durable;self.bundles=[];self.bundle_attempts=[]
        self.offers={};self.used={};self.retired={};self.induced=induced;self.induced_use=None;self.graph_use=None;self.graph=graph;self.cut_use=None;self.cut=cut;self.cut_wide=cut_wide;self.occurrence=occurrence;self.occurrence_counts=occurrence_counts;self.occurrence_use=None;self.hyper=hyper;self.batch=batch;self.programs=programs;self.reuse=reuse;self.composition=composition;self.subprogram_learning=learning;self.economics=economics;self.economic_feedback=feedback;self.capabilities=capabilities;self.capability_composition=capability_composition;self.parameterized=parameterized;self.proof_composition=proof_composition;self.views=views;self.view_learning=view_learning
    def catalogue(self):
        return self.a.call('session/choices',self.a.seq(*self.examples),self.a.seq(*self.entries),*((self.a.seq(*self.bundles),) if self.bundles else ()))
    def has_state(self):return bool(self.examples or self.entries or self.offers or self.bundles)
    def inherit(self,c):
        if not self.enabled or self.has_state():raise Invalid('foreign construction inheritance')
        # Input catalogue is an internally published and verified region;
        # independently rehearse its exact origins before each activation.
        ex,es=verify_catalogue(self.a,self.m,c,self.cap)
        check_cut_mode(es,self.cut,self.cut_wide)
        check_occurrence_mode(es,self.occurrence,self.occurrence_counts,self.hyper,self.batch,self.programs,self.reuse,self.composition,self.subprogram_learning,self.economics,self.economic_feedback,self.capabilities,self.capability_composition,self.parameterized,self.proof_composition,self.views,self.view_learning)
        if not self.graph and any(e.op=='definition/choice-origin-graph' for e in es):raise Invalid('foreign graph origin mode')
        from . import durable_fragments as DF
        bundles=DF.catalogue_bundles(c)
        if bundles and not self.durable:raise Invalid('durable fragments disabled')
        if any((b.op=='definition/induced-bundle')!=self.induced for b in bundles):raise Invalid('foreign interface catalogue mode')
        self.inherited=c;self.examples=list(ex);self.entries=list(es);self.bundles=list(bundles)
    def observe_tree(self,p,memo,goal_uses=(),composed_uses=()):
        if not self.enabled or not self.cap:return ()
        a,m=self.a,self.m;new=[];todo=[p];seen=set()
        while todo and len(seen)<MAX_NODES and len(self.examples)<MAX_EXAMPLES:
            q=todo.pop();m.pay('choice_proof_visit')
            if q in seen:continue
            seen.add(q)
            if q.op not in ('proof/step','proof/scoped-step'):continue
            g,r,pl,cs=q.args;todo.extend(reversed(cs.args))
            if q.op!='proof/step' or r is not a.symbol('exists-intro'):continue
            if any(z.args[0] is g for z in self.examples):continue
            if key_record(memo,C.task(a,g),q) is None:continue
            source(a,m,q)
            for use in goal_uses:
                if len(self.entries)>=self.cap:break
                if use.args[1].args[2] is not q:continue
                e=single_origin(a,m,q,use)
                if not any(z.args[:2]==e.args[:2] for z in self.entries):self.entries.append(e);new.append(e)
            for use in composed_uses:
                if len(self.entries)>=self.cap:break
                if use.args[1].args[2] is not q:continue
                try:e=composed_origin(a,m,q,use,self.entries)
                except Invalid:continue
                if not any(z.args[:2]==e.args[:2] for z in self.entries):self.entries.append(e);new.append(e)
            if self.induced_use is not None and self.induced_use.args[1].args[2] is q and len(self.entries)<self.cap:
                e=induced_origin(a,m,q,self.induced_use,self.examples,self.entries,self.bundles)
                if not any(z.args[:2]==e.args[:2] for z in self.entries):self.entries.append(e);new.append(e)
            if self.graph_use is not None and self.graph_use.args[1].args[2] is q and len(self.entries)<self.cap:
                e=graph_origin(a,m,q,self.graph_use,self.examples,self.entries,self.bundles)
                if not any(z.args[:2]==e.args[:2] for z in self.entries):self.entries.append(e);new.append(e)
            if self.cut_use is not None and self.cut_use.args[1].args[2] is q and len(self.entries)<self.cap:
                e=cut_origin(a,m,q,self.cut_use,self.examples,self.entries,self.bundles)
                if not any(z.args[:2]==e.args[:2] for z in self.entries):self.entries.append(e);new.append(e)
            if self.occurrence_use is not None and self.occurrence_use.args[1].args[2] is q and len(self.entries)<self.cap:
                e=occurrence_origin(a,m,q,self.occurrence_use,self.examples,self.entries,self.bundles)
                if not any(z.args[:2]==e.args[:2] for z in self.entries):self.entries.append(e);new.append(e)
            for old in self.examples:
                if len(self.entries)>=self.cap:break
                try:e=origin(a,m,old,q)
                except Invalid:continue
                if any(z.args[:2]==e.args[:2] for z in self.entries):continue
                self.entries.append(e);new.append(e)
            self.examples.append(q)
        self.bundle_attempts=[]
        if self.durable:
            from . import durable_fragments as DF, induced_interfaces as IF
            for e in new:
                if len(self.bundles)>=DF.MAX_BUNDLES:break
                before=m.paid
                try:b=(IF if self.induced else DF).compile_origin(a,m,e);reason='' if b is not None else 'unsupported construction origin'
                except Invalid as exc:b=None;reason=str(exc)
                self.bundle_attempts.append((e,b,reason,m.paid-before))
                if b is not None:self.bundles.append(b)
        return tuple(new)
    def candidates(self,t):
        if not self.enabled or not self.entries or len(self.offers)>=MAX_OFFERS:return ()
        a,m=self.a,self.m;g,c=O.need(t,'task/prove',2)
        if c is not C.empty(a):return ()
        out=[];seen=set()
        for e in self.entries:
            if len(out)>=min(4,MAX_OFFERS-len(self.offers)):break
            r,program,p,q=e.args
            if e.op=='definition/choice-origin-occurrence':
                from . import occurrence_interfaces as OI
                if OI.is_view(q.args[1].args[1]):continue # view learning only competes through exact view stage
            if g is p.args[0] or e.op=='definition/choice-origin' and g is q.args[0]:continue
            if any(o.args[:2]==(t,e) for o in self.offers.values()):continue
            try:payload=execute(a,m,program,g)
            except Invalid:continue
            if payload in seen:continue
            seen.add(payload);out.append((e,payload))
        return tuple(out)
    def offer(self,t,entry,payload,j):
        a,m=self.a,self.m
        if entry not in self.entries or j.key in self.offers or len(self.offers)>=MAX_OFFERS:raise Invalid('foreign construction offer')
        edge,k=O.need(j.state,'worklet/edge',2);r,pl,ns=edge.args
        if j.task is not t or j.lane!='choice' or k.atom!=0 or r is not entry.args[0] or pl is not payload or execute(a,m,entry.args[1],t.args[0]) is not payload or ns.args!=C.checked_premises(a,m,t,r.atom,pl.args):
            raise Invalid('unbound construction offer')
        o=a.call('choice/offer',t,entry,j.key,edge);self.offers[j.key]=o;return o
    def consume(self,j,record,memo):
        if j.key not in self.offers:return None
        a=self.a;o=self.offers[j.key];t,e,k,edge=o.args
        if j.lane!='choice' or key_record(memo,t,record.args[2]) is not record or record.args[2].args[1:3]!=edge.args[:2] or j.state.args!=(edge,a.atom(len(edge.args[2].args))):
            raise Invalid('construction was not the consuming proof route')
        row=a.call('choice/use',o,record);self.used[k]=row;return row
    def retire(self,j):
        if j.key in self.offers and j.key not in self.used:
            self.retired[j.key]=self.offers[j.key]
    def snapshot(self):
        a=self.a
        return a.call('library/choice-state',self.inherited,self.catalogue(),a.seq(*self.offers.values()),a.seq(*self.used.values()),a.seq(*self.retired.values()),*((self.induced_use or self.graph_use or self.cut_use or self.occurrence_use,) if self.induced_use is not None or self.graph_use is not None or self.cut_use is not None or self.occurrence_use is not None else ()))
    @classmethod
    def restore(cls,a,m,cap,enabled,wire,memo,agenda,trusted=None,cert=None,durable=False,induced=False,graph=False,cut=False,cut_wide=False,occurrence=False,occurrence_counts=False,hyper=False,batch=False,programs=False,reuse=False,composition=False,learning=False,economics=False,feedback=False,capabilities=False,capability_composition=False,parameterized=False,proof_composition=False,views=False,view_learning=False):
        b=cls(a,m,cap,enabled,durable,induced,graph,cut,cut_wide,occurrence,occurrence_counts,hyper,batch,programs,reuse,composition,learning,economics,feedback,capabilities,capability_composition,parameterized,proof_composition,views,view_learning)
        if wire is None:
            if trusted is not None and trusted is not empty(a):raise Invalid('missing construction inheritance')
            return b
        if not enabled:raise Invalid('construction checkpoint disabled')
        fields=O.need(wire,'library/choice-state')
        if len(fields) not in ((5,6) if induced or occurrence else (5,)):raise Invalid('construction checkpoint arity')
        inherited,cat,offers,uses,retired=fields[:5]
        if inherited is not (trusted if trusted is not None else empty(a)):raise Invalid('unearned inherited construction')
        ix,ie=verify_catalogue(a,m,inherited,cap);ex,es=verify_catalogue(a,m,cat,cap)
        check_cut_mode(es,cut,cut_wide)
        check_occurrence_mode(es,occurrence,occurrence_counts,hyper,batch,programs,reuse,composition,learning,economics,feedback,capabilities,capability_composition,parameterized,proof_composition,views,view_learning)
        if not graph and any(e.op=='definition/choice-origin-graph' for e in es):raise Invalid('checkpoint graph origin disabled')
        if ex[:len(ix)]!=ix or es[:len(ie)]!=ie:raise Invalid('changed construction inheritance')
        recent=ex[len(ix):]
        if recent:
            todo=[] if cert is None or cert.kind=='atom' else [cert];seen=set()
            while todo and len(seen)<MAX_NODES:
                p=todo.pop();m.pay('choice_checkpoint_source_visit')
                if p in seen:continue
                seen.add(p);todo.extend(reversed(p.args[3].args))
            for p in recent:
                if p not in seen or key_record(memo,C.task(a,p.args[0]),p) is None:raise Invalid('unobserved local construction')
        from . import durable_fragments as DF
        ib=DF.catalogue_bundles(inherited);bs=DF.catalogue_bundles(cat)
        if bs[:len(ib)]!=ib or (bs and not durable) or any(row.args[0] not in es[len(ie):] for row in bs[len(ib):]):
            raise Invalid('changed fragment inheritance')
        if any((row.op=='definition/induced-bundle')!=induced for row in bs):raise Invalid('checkpoint foreign interface mode')
        if len(fields)==6:
            use=fields[5]
            if use.op=='graph/use' and not graph:raise Invalid('checkpoint graph disabled')
            if use.op=='cut/use' and not cut:raise Invalid('checkpoint cut disabled')
            if use.op=='occurrence/use' and not occurrence:raise Invalid('checkpoint occurrence disabled')
            ic,receipt=O.need(use,use.op if use.op in ('graph/use','cut/use','occurrence/use') else 'induction/use',2)
            if ic is not inherited or cert is None or receipt.args[2] is not cert or key_record(memo,C.task(a,cert.args[0]),cert) is None:
                raise Invalid('checkpoint induced consuming proof')
            if use.op=='occurrence/use':
                from . import occurrence_interfaces as OI
                if OI.is_view(receipt.args[1]) and (not views or OI.view_learning(receipt.args[1])!=view_learning):raise Invalid('checkpoint structural view mode')
                if OI.mode(receipt.args[1])!=(occurrence_counts,hyper,batch) or OI.program_mode(receipt.args[1])!=(programs,reuse) or OI.composition_mode(receipt.args[1])!=composition or OI.subprogram_mode(receipt.args[1])!=learning or OI.economic_mode(receipt.args[1])!=(economics,feedback) or OI.capability_mode(receipt.args[1])!=capabilities or OI.capability_composition_mode(receipt.args[1])!=capability_composition or OI.parameterized_mode(receipt.args[1])!=parameterized or OI.proof_composition_mode(receipt.args[1])!=proof_composition:raise Invalid('checkpoint occurrence mode')
                occurrence_origin(a,m,cert,use,ix,ie,ib);b.occurrence_use=use
            elif use.op=='cut/use':
                if receipt.args[0].args[7].atom and not cut_wide:raise Invalid('checkpoint wider cut disabled')
                cut_origin(a,m,cert,use,ix,ie,ib);b.cut_use=use
            elif use.op=='graph/use':
                graph_origin(a,m,cert,use,ix,ie,ib);b.graph_use=use
            else:
                induced_origin(a,m,cert,use,ix,ie,ib);b.induced_use=use
        b.inherited=inherited;b.examples=list(ex);b.entries=list(es);b.bundles=list(bs)
        if any(z.kind!='tuple' for z in (offers,uses,retired)) or len(offers.args)>MAX_OFFERS:raise Invalid('construction checkpoint bound')
        for o in offers.args:
            t,e,k,edge=O.need(o,'choice/offer',4);r,pl,ns=O.need(edge,'agenda/edge',3)
            n,=O.need(k,'worklet/id',1)
            if e not in es or k in b.offers or type(n.atom) is not int or not 0<=n.atom<agenda.next_id or t.op!='task/prove' or r is not e.args[0] or execute(a,m,e.args[1],t.args[0]) is not pl or ns.args!=C.checked_premises(a,m,t,r.atom,pl.args):
                raise Invalid('foreign construction offer state')
            b.offers[k]=o
        for row in uses.args:
            o,record=O.need(row,'choice/use',2);t,e,k,edge=O.need(o,'choice/offer',4)
            if b.offers.get(k) is not o or k in b.used or key_record(memo,t,record.args[2]) is not record or record.args[2].args[1:3]!=edge.args[:2]:raise Invalid('foreign construction use')
            b.used[k]=row
        for o in retired.args:
            _,_,k,_=O.need(o,'choice/offer',4)
            if b.offers.get(k) is not o or k in b.used or k in b.retired:raise Invalid('foreign construction retirement')
            b.retired[k]=o
        for k,o in b.offers.items():
            j=agenda.jobs.get(k)
            if j is None:
                if k not in b.used and k not in b.retired:raise Invalid('missing construction outcome')
            elif k in b.used or k in b.retired or j.task is not o.args[0] or j.kind!='edge' or j.lane!='choice' or j.state.args[0] is not o.args[3]:raise Invalid('foreign construction worklet')
        return b


def key_record(memo,t,p):
    r=memo.get(t)
    return r if r is not None and r.args[2] is p else None
