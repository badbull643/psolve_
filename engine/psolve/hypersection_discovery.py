"""CP70: hypergraph sections and recursive callable substitution.

A section is an executable program (incident callable collection, remaining
coordinates) -> candidate coordinate. Its projection and solver are acquired
or composed from generic arithmetic and earlier executable programs. No
Gaussian elimination, polynomial extraction, coefficient rules, domain scan,
or external solver. Empirical section validity is not a logical implication:
only replay of the original nested existential claim certifies a witness.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import product
from fractions import Fraction
import heapq,hashlib
from . import adaptive_collection as AC, collection_discovery as CD, relational_discovery as D, universal_discovery as U
from . import base_objects as O, base_engine as B, reasoning as R, scoped_proof as C, proof_rules as Q
from .program_kernel import Invalid
arg,app,call,inv,lam=D.arg,D.app,D.call,D.invoke,D.lam
HEADS=D.HEADS

def named(p):return tuple(dict.fromkeys(D.deps(p)))
def free(p):
    op,*xs=p
    if op=='arg':return {xs[0]}
    if op in ('lambda','literal','named'):return set()
    return set().union(*(free(q) for q in xs if isinstance(q,tuple)))

def substitute(p,replacements):
    op,*xs=p
    if op=='arg':return replacements[xs[0]]
    if op in ('lambda','literal','named'):return p
    return (op,*(substitute(q,replacements) if isinstance(q,tuple) else q for q in xs))

def numeric_nodes(p):
    yield p
    if p[0]=='apply':
        for q in p[2:]:yield from numeric_nodes(q)

def encode_rows(rows):return [[R.encode(x) for x in row] for row in rows]

@dataclass(frozen=True)
class Edge:
    key: tuple
    sides: tuple

@dataclass(frozen=True)
class State:
    active: tuple
    edges: tuple
    restore: tuple
    chain: tuple=()

class Hypergraph:
    """Binder/occurrence incidence from the original syntax. A constraint
    hyperedge carries all variables it actually depends on, plus its subterms.
    """
    def __init__(self,a,m,g):
        self.binders=[];self.domains=[];self.vertices=[];self.edges=[]
        while g.op=='term/exists':
            m.pay('hs_binder');v,d,g=O.need(g,'term/exists',3)
            if v in self.binders or d.op!='term/dom_integers':raise Invalid('unsupported binder')
            lo,hi=d.args
            self.binders.append(v);self.domains.append((Q.literal(a,lo),Q.literal(a,hi)))
        if not self.binders:raise Invalid('no existential claim')
        self.body=g
        def compile(n,path):
            m.pay('hs_numeric_vertex')
            if n in self.binders:p=arg(self.binders.index(n))
            elif n.op=='term/const':p=D.literal(Q.literal(a,n))
            elif n.op and n.op[5:] in HEADS:
                p=app(n.op[5:],*(compile(x,(*path,i)) for i,x in enumerate(n.args)))
            else:raise Invalid('non-numeric incidence')
            self.vertices.append((path,tuple(sorted(free(p))),p));return p
        def visit(n,path):
            m.pay('hs_constraint_vertex')
            if n.op=='term/and':
                for i,x in enumerate(n.args):visit(x,(*path,i))
            elif n.op=='term/eq':
                s=tuple(compile(x,(*path,i)) for i,x in enumerate(n.args))
                if len(s)!=2:raise Invalid('equality incidence')
                self.edges.append(Edge(path,s))
            else:raise Invalid('unsupported constraint')
        visit(g,())
        self.n=len(self.binders)
    def initial(self):return State(tuple(range(self.n)),tuple(self.edges),tuple(arg(i) for i in range(self.n)))
    def evidence(self):
        return dict(arity=self.n,vertices=self.vertices,edges=[dict(path=e.key,sides=e.sides,support=tuple(sorted(set().union(*(free(p) for p in e.sides))))) for e in self.edges])

class VM:
    """Task-local, exact semantic memoization of immutable program execution.
    Named programs are content addressed and never replaced. No cache populated
    from reference solutions. All misses use the same primitive kernel.
    """
    def __init__(self,m,defs):self.m=m;self.defs=defs;self.cache={}
    def execute(self,p,args,stack=()):
        m=self.m;m.pay('hs_vm_lookup')
        key=(p,args)
        try:
            if key in self.cache:return self.cache[key]
        except TypeError:key=None
        op,*xs=p
        if op=='arg':
            if not 0<=xs[0]<len(args):raise Invalid('arg')
            v=args[xs[0]]
        elif op=='literal':
            v=R.decode(list(xs[0]));U.quote_number(m,v)
        elif op=='named':
            if xs[0] in stack or xs[0] not in self.defs:raise Invalid('unknown/cyclic name')
            d=self.defs[xs[0]];v=U.Closure(d['arity'],d['program'])
        elif op=='lambda':v=U.Closure(xs[0],xs[1])
        elif op=='tuple':v=tuple(self.execute(q,args,stack) for q in xs)
        elif op=='get':
            v=self.execute(xs[0],args,stack)
            if not isinstance(v,tuple) or not 0<=xs[1]<len(v):raise Invalid('collection index')
            v=v[xs[1]]
        elif op=='bind':
            fn=self.execute(xs[0],args,stack);ps=tuple(self.execute(q,args,stack) for q in xs[1:])
            if not isinstance(fn,U.Closure) or len(ps)>fn.arity:raise Invalid('bind')
            v=CD.Bound(fn,ps)
        elif op=='apply':v=U.step(m,xs[0],tuple(self.execute(q,args,stack) for q in xs[1:]))
        elif op=='invoke':
            fn=self.execute(xs[0],args,stack);ps=tuple(self.execute(q,args,stack) for q in xs[1:])
            v=self.invoke(fn,ps,(*stack,xs[0][1]) if xs[0][0]=='named' else stack)
        else:raise Invalid('unknown instruction')
        if key is not None:self.cache[key]=v
        return v
    def invoke(self,fn,args,stack=()):
        self.m.pay('hs_vm_invoke')
        if isinstance(fn,CD.Observed):
            if len(args)!=1:raise Invalid('observed arity')
            if args[0] not in fn.cache:fn.cache[args[0]]=self.invoke(fn.fn,args,stack)
            return fn.cache[args[0]]
        if isinstance(fn,CD.Bound):return self.invoke(fn.fn,(*fn.prefix,*args),stack)
        if not isinstance(fn,U.Closure) or fn.arity!=len(args):raise Invalid('closure arity')
        return self.execute(fn.body,args,stack)

def section_program(arity,ports,scalar,method,target,anchors):
    # Port functions take (all local parameters, focus). Bind the parameters
    # as real closures and give the resulting collection to CP68's transformer.
    funcs=('tuple',*(('bind',('get',arg(0),j),*(arg(i) for i in range(1,arity))) for j in range(ports)))
    fn=inv(lam(1,CD.transformer(scalar)),funcs)
    return call(method,fn,D.literal(target),*(D.literal(x) for x in anchors))

def section_name(arity,ports,p):return hashlib.sha256(U.canon(('hypersection',arity,ports,p))).hexdigest()

def cross_program(arity,ports,scalar,anchor):
    funcs=('tuple',*(('bind',('get',arg(0),j),*(arg(i) for i in range(1,arity))) for j in range(ports)))
    return inv(inv(lam(1,CD.transformer(scalar)),funcs),D.literal(anchor))
def cross_name(arity,ports,p,target):return hashlib.sha256(U.canon(('cross_projection',arity,ports,p,R.encode(target)))).hexdigest()

class Book:
    def __init__(self,prior):
        self.prior=AC.import_book(prior);self.sections={};self.crosses={};self.stats=Counter();self.events=[]
    def defs(self):return {**self.prior.all_defs(),**self.sections,**self.crosses}
    def emit(self,m,e):m.pay('hs_event',1+len(U.canon(e))//64);self.events.append(e)
    def define(self,m,p,ports,arity,method,target,anchors,origin):
        prog=section_program(arity,ports,p,method,target,anchors)
        k=section_name(arity,ports,prog);m.pay('hs_section_name',1+len(U.canon(prog))//32)
        if k not in self.sections:
            ds=named(prog)
            if any(d not in self.defs() for d in ds):raise Invalid('unbound section definition')
            d=dict(kind='hypersection',arity=arity,ports=ports,scalar=p,method=method,target=R.encode(target),
                   anchors=[R.encode(v) for v in anchors],program=prog,dependencies=ds,origin=origin)
            self.emit(m,dict(kind='section_defined',name=k,definition=d));self.sections[k]=d
        return k
    def define_cross(self,m,p,ports,arity,anchor,target,origin):
        prog=cross_program(arity,ports,p,anchor);k=cross_name(arity,ports,prog,target)
        m.pay('hs_cross_name',1+len(U.canon(prog))//32)
        if k not in self.crosses:
            ds=named(prog)
            if any(d not in self.defs() for d in ds):raise Invalid('cross dependency')
            d=dict(kind='cross_projection',arity=arity,ports=ports,scalar=p,anchor=R.encode(anchor),target=R.encode(target),program=prog,dependencies=ds,origin=origin)
            self.emit(m,dict(kind='cross_defined',name=k,definition=d));self.crosses[k]=d
        return k
    def rank(self,k):return (-Fraction(1+self.stats[k,'proof'],2+self.stats[k,'trial']),k)
    def snapshot(self):return dict(prior=self.prior.snapshot(),sections=self.sections,crosses=self.crosses,stats=[[k,t,v] for (k,t),v in sorted(self.stats.items())])
    def credit(self,chain,ok):
        for k in dict.fromkeys(q.get('section',q.get('cross')) for q in chain):
            self.stats[k,'trial']+=1;self.stats[k,'proof']+=int(ok)

def import_book(data):
    b=Book(data['prior']);b.sections={k:dict(d,scalar=U.tupleize(d['scalar']),program=U.tupleize(d['program'])) for k,d in data['sections'].items()}
    b.crosses={k:dict(d,scalar=U.tupleize(d['scalar']),program=U.tupleize(d['program'])) for k,d in data.get('crosses',{}).items()}
    b.stats.update({(k,t):v for k,t,v in data['stats']});return b

def context_points(n):
    if n==0:yield ();return
    # Vary one coordinate at a time and then every coordinate together.
    # These are counterfactual probes, never the quantifier domain bounds.
    for offset in D.coordinates():
        base=tuple(2+i+offset for i in range(n));yield base
        for i in range(n):
            yield tuple(v+1 if j==i else v for j,v in enumerate(base))
        yield tuple(-v for v in base)

def state_evidence(s):return dict(active=s.active,edges=[dict(path=e.key,sides=e.sides) for e in s.edges],restore=s.restore,chain=s.chain)
def state_key(s):return hashlib.sha256(U.canon((s.active,tuple((e.key,e.sides) for e in s.edges),s.restore))).hexdigest()

class Search:
    def __init__(self,m,book,graph,record,old,sections=True,coupled=True,cross=True):
        self.m,self.book,self.graph,self.record,self.old=m,book,graph,record,old
        self.sections,self.coupled,self.cross=sections,coupled,cross;self.vm=VM(m,book.defs());self.used_states=set()
    def sync(self):self.vm.defs.update(self.book.defs())
    def ports(self,edge,focus):
        support=tuple(sorted(set().union(*(free(p) for p in edge.sides))))
        order=tuple(i for i in support if i!=focus)+(focus,)
        def reindex(p):
            # Sparse local support, with eliminated variable last.
            if p[0]=='arg':return arg(order.index(p[1]))
            if p[0] in ('lambda','literal','named'):return p
            return tuple(reindex(q) if isinstance(q,tuple) else q for q in p)
        out=[reindex(p) for p in edge.sides];seen=set(out)
        for p in edge.sides:
            for q in numeric_nodes(p):
                self.m.pay('hs_incidence_port');z=reindex(q)
                if z not in seen:seen.add(z);out.append(z)
        return order,tuple(out)
    def observe(self,ports,arity):
        m=self.m;groups=[];seen=set();need=1 if arity==1 else arity+1
        for ctx in context_points(arity-1):
            if ctx in seen:continue
            seen.add(ctx);rows=[]
            # Observations are offered in bounded batches per context; an
            # undefined context cannot monopolize the sampling lane.
            for i,x in enumerate(D.coordinates()):
                if i>=14 and arity>1:break
                m.pay('hs_probe')
                try:vs=tuple(self.vm.execute(p,(*ctx,x)) for p in ports)
                except Invalid:yield None;continue
                rows.append((x,*vs));yield None
                if len(rows)==7:break
            if len(rows)==7:groups.append((ctx,tuple(rows)))
            if len(groups)>=need:return tuple(groups)
        return tuple(groups)
    def proposals(self,ports,groups,arity):
        """Generate projections over every observed incidence port, not a
        classification of numerator, denominator, coefficient or monomial."""
        m=self.m;b=self.book;rd=b.prior.rd.defs;td=b.prior.defs
        rr=tuple(r[1:] for _,rows in groups for r in rows);n=len(rr)
        vectors=CD.equalized(rr);cols=tuple(zip(*vectors));memo=AC.VectorMemo(m)
        seen=set();relations=[];features=[];fs=set();extra=[]
        for i,v in enumerate(cols):
            m.pay('hs_vector_seed',len(v))
            if v not in fs:fs.add(v);features.append((v,arg(i)))
            if i>=2 and v not in {cols[j] for j in extra}:extra.append(i)
        features.sort(key=lambda z:len(set(z[0]))==1);extra.sort(key=lambda i:len(set(cols[i]))==1)
        def offer(p,v,key=None,ids=None):
            m.pay('hs_projection_alias',len(v))
            if not CD.invariant(v,n):return None
            # A section must be meaningful and nonconstant in each sampled
            # context, not merely across the remaining parameters.
            ys=v[2*n:];offset=0
            for _,rows in groups:
                size=len(rows)
                if len(set(ys[offset:offset+size]))<2:return None
                offset+=size
            if v not in seen:seen.add(v);relations.append((v,p))
            else:
                # A previously admitted projection can still be retried as
                # a different learned section; all other sample aliases merge.
                if key is None:return None
            return p,v,ids,key
        def prior_sections():
            if not self.sections:return
            for k in sorted(b.sections,key=b.rank):
                d=b.sections[k]
                if d['arity']!=arity:continue
                for ix in product(extra,repeat=d['ports']-2):
                    m.pay('hs_section_binding');ids=(0,1,*ix)
                    if len(set(ids))!=len(ids):yield None;continue
                    p=CD.remap(d['scalar'],dict(enumerate(ids)))
                    try:v=memo.eval(d['scalar'],tuple(cols[i] for i in ids),rd,td)
                    except Invalid:yield None;continue
                    yield offer(p,v,k,ids)
        def inherited():
            # The already-acquired scalar difference/ratio projections and
            # recursively composed collection transformers are real programs.
            for k in b.prior.rd.rank(m,'projection'):
                p=call(k,arg(0),arg(1))
                try:v=memo.eval(p,cols,rd,td)
                except Invalid:yield None;continue
                yield offer(p,v)
            for k in sorted(td,key=b.prior.order):
                d=td[k]
                for ix in product(extra,repeat=d['ports']-2):
                    m.pay('hs_transformer_binding');ids=(0,1,*ix)
                    if len(set(ids))!=len(ids):yield None;continue
                    p=('project',k,*(arg(i) for i in ids))
                    try:v=memo.eval(d['scalar'],tuple(cols[i] for i in ids),rd,td)
                    except Invalid:yield None;continue
                    yield offer(p,v)
        def fresh():
            for h in HEADS:
                for i,j in ((0,1),(1,0)):
                    p=app(h,arg(i),arg(j))
                    try:v=memo.op(h,cols[i],cols[j])
                    except Invalid:yield None;continue
                    yield offer(p,v)
            i=0
            while i<len(relations):
                a,p=relations[i]
                for z,q in features:
                    for h in HEADS:
                        for vv,ww,pp,qq in ((a,z,p,q),(z,a,q,p)):
                            m.pay('hs_relation_offer')
                            try:v=memo.op(h,vv,ww)
                            except Invalid:yield None;continue
                            yield offer(app(h,pp,qq),v)
                i+=1
            for v,p in AC.SharedBank(m,vectors,tuple(q for _,q in features),memo).stream():
                yield offer(p,v) if p is not None else None
        lanes={'0section':prior_sections(),'1prior':inherited(),'2fresh':fresh()};paid=Counter();turn=Counter()
        while lanes:
            m.pay('hs_projection_dispatch',len(lanes));k=min(lanes,key=lambda x:(paid[x],turn[x],x));before=m.paid
            try:r=next(lanes[k])
            except (StopIteration,Invalid):del lanes[k];yield None;continue
            paid[k]+=m.paid-before+1;turn[k]+=1;yield r
    def check(self,s,edge,focus,order,ports,groups,proposal):
        m=self.m;b=self.book;self.sync();p,v,ids,known=proposal;arity=len(order)
        if ids is None:
            ids=(0,1,*sorted(CD.used(p)-{0,1}));p=CD.remap(p,{z:i for i,z in enumerate(ids)})
        else:p=b.sections[known]['scalar']
        selected=tuple(ports[i] for i in ids);funcs=tuple(U.Closure(arity,q) for q in selected)
        n=sum(len(rows) for _,rows in groups);target=v[0];ys=v[2*n:]
        method_names=(b.sections[known]['method'],) if known else b.prior.method_names(m)
        for k in method_names:
            d=self.vm.defs[k];w=d['arity']-2
            if w<0 or w+4>7:continue
            if known:
                old=b.sections[known]
                if target!=R.decode(old['target']):continue
                anchors=tuple(R.decode(a) for a in old['anchors'])
            else:anchors=tuple(r[0] for r in groups[0][1][:w])
            if len(anchors)!=w:continue
            offset=0;predictions=[];ok=True
            try:
                for ctx,rows in groups:
                    # Partial application of actual local N-ary port programs.
                    fns=tuple(CD.Bound(f,ctx) for f in funcs)
                    fn=self.vm.execute(CD.transformer(p),(fns,))
                    out=ys[offset:offset+len(rows)];offset+=len(rows)
                    obs=CD.Observed(fn,dict(zip((r[0] for r in rows),out)))
                    checks=[(r[0],y) for r,y in zip(rows,out) if r[0] not in anchors]
                    if len(checks)<4:ok=False;break
                    for x,y in checks:
                        m.pay('hs_method_check')
                        if self.vm.execute(d['program'],(obs,y,*anchors))!=x:ok=False;break
                    if not ok:break
                    # Validate the non-memoized projection and method on the
                    # original callable behavior, and the section's original
                    # equality on the predicted coordinate in this context.
                    z=self.vm.execute(d['program'],(fn,target,*anchors))
                    if self.vm.execute(ports[0],(*ctx,z))!=self.vm.execute(ports[1],(*ctx,z)):
                        ok=False;break
                    predictions.append((ctx,z))
            except Invalid:ok=False
            if not ok:yield None;continue
            origin=dict(problem=self.record,state=state_key(s),edge=edge.key,focus=focus,order=order,indices=ids,ports=selected,
                        groups=[dict(context=[R.encode(x) for x in ctx],rows=encode_rows(rows)) for ctx,rows in groups],
                        target=R.encode(target),outputs=[R.encode(y) for y in ys],method=k,anchors=[R.encode(a) for a in anchors],
                        predictions=[[ [R.encode(x) for x in ctx],R.encode(z)] for ctx,z in predictions])
            name=known or b.define(m,p,len(ids),arity,k,target,anchors,origin)
            self.sync()
            # The stored section itself must execute on every observed
            # context; its source graph is passed as callable values.
            try:
                if any(self.vm.execute(call(name,arg(0),*(arg(i) for i in range(1,arity))),(funcs,*ctx))!=z for ctx,z in predictions):
                    raise Invalid('section replay discrepancy')
            except Invalid:yield None;continue
            b.emit(m,dict(kind='section_binding',name=name,inherited=name in self.old,**origin))
            yield (name,order,selected,tuple(z for _,z in predictions))
    def option(self,s,edge,focus):
        order,ports=self.ports(edge,focus);arity=len(order)
        groups=yield from self.observe(ports,arity)
        if len(groups)<(1 if arity==1 else arity+1):return
        self.book.emit(self.m,dict(kind='section_observed',problem=self.record,state=state_key(s),edge=edge.key,focus=focus,
            order=order,ports=ports,groups=[dict(context=[R.encode(x) for x in ctx],rows=encode_rows(rs)) for ctx,rs in groups]))
        mappings=set()
        for r in self.proposals(ports,groups,arity):
            if r is not None:
                for q in self.check(s,edge,focus,order,ports,groups,r):
                    if q is not None:
                        self.m.pay('hs_mapping_alias',len(q[3]))
                        if q[3] in mappings:yield None;continue
                        mappings.add(q[3])
                    yield q
            yield None
    def reduce(self,s,edge,focus,result):
        m=self.m;name,order,ports,_=result;keep=tuple(i for i in range(len(s.active)) if i!=focus)
        # This is generic callable substitution, not an algebraic rewrite:
        # the selected section is a named program and its actual source
        # subgraph programs are captured as arguments.
        expr=call(name,('tuple',*(lam(len(order),p) for p in ports)),*(arg(keep.index(i)) for i in order[:-1]))
        replacements=tuple(expr if i==focus else arg(keep.index(i)) for i in range(len(s.active)))
        edges=[]
        for e in s.edges:
            if e.key==edge.key:continue
            ss=tuple(substitute(p,replacements) for p in e.sides)
            m.pay('hs_substitute',1+len(U.canon(ss))//64)
            if not set().union(*(free(p) for p in ss)):
                try:
                    if self.vm.execute(ss[0],())!=self.vm.execute(ss[1],()):return None
                except Invalid:return None
            else:edges.append(Edge(e.key,ss))
        restore=tuple(substitute(p,replacements) for p in s.restore)
        chain=(*s.chain,dict(kind='section',section=name,edge=edge.key,focus=s.active[focus],local_focus=focus,order=order,ports=ports))
        z=State(tuple(s.active[i] for i in keep),tuple(edges),restore,chain)
        self.book.emit(m,dict(kind='reduced',parent=state_key(s),state=state_key(z),data=state_evidence(z)))
        return z
    def expand_sections(self,s):
        m=self.m;opts=[]
        for e in s.edges:
            sup=tuple(sorted(set().union(*(free(p) for p in e.sides))))
            if not sup:
                try:
                    if self.vm.execute(e.sides[0],())!=self.vm.execute(e.sides[1],()):return
                except Invalid:return
                continue
            if not self.coupled and len(sup)>1:continue
            for f in sup:
                # Incidence sparsity is the only ordering feature; no equation
                # family recognition or coefficient ranking.
                degree=sum(f in set().union(*(free(p) for p in z.sides)) for z in s.edges)
                opts.append((len(sup),-degree,len(U.canon(e.sides)),f,e))
        opts.sort(key=lambda q:q[:4])
        jobs=[];serial=0
        # Lazy admission: offer each option at the current search frontier;
        # sparsity/degree break ties, but no option has a hard limit.
        offset=0
        for width,negdeg,size,f,e in opts:
            m.pay('hs_option_offer')
            heapq.heappush(jobs,(offset,width,negdeg,serial,e,f,self.option(s,e,f)));serial+=1
            # Estimate the paid observation work from the actual syntax size.
            # This is an initial lead, not a ceiling on later options.
            offset+=max(1,size*(width+1)*3)
        while jobs:
            m.pay('hs_option_dispatch');cost,width,nd,i,e,f,gen=heapq.heappop(jobs);before=m.paid
            try:r=next(gen)
            except (StopIteration,Invalid):yield None;continue
            heapq.heappush(jobs,(cost+m.paid-before+1,width,nd,i,e,f,gen))
            if r is not None:
                z=self.reduce(s,e,f,r)
                if z is not None:yield z
            yield None
    def cross_option(self,s,edges,focus):
        m=self.m;b=self.book
        support=tuple(sorted(set().union(*(free(p) for e in edges for p in e.sides))))
        order=tuple(i for i in support if i!=focus)+(focus,);arity=len(order)
        def reindex(p):
            if p[0]=='arg':return arg(order.index(p[1]))
            if p[0] in ('lambda','literal','named'):return p
            return tuple(reindex(q) if isinstance(q,tuple) else q for q in p)
        ports=[reindex(p) for e in edges for p in e.sides];seen=set(ports)
        for e in edges:
            for p in e.sides:
                for q in numeric_nodes(p):
                    m.pay('hs_cross_port');z=reindex(q)
                    if z not in seen:seen.add(z);ports.append(z)
        ports=tuple(ports)
        groups=yield from self.observe(ports,arity)
        if len(groups)<arity+1:return
        paths=tuple(e.key for e in edges)
        encgroups=[dict(context=[R.encode(x) for x in ctx],rows=encode_rows(rs)) for ctx,rs in groups]
        b.emit(m,dict(kind='cross_observed',problem=self.record,state=state_key(s),edges=paths,focus=focus,order=order,ports=ports,groups=encgroups))
        raw=tuple(r[1:] for _,rs in groups for r in rs);n=len(raw);diagonal=[]
        for row in raw:
            for a,c in product(row[:2],row[2:4]):
                diagonal.append((a,a,c,c,*row[4:]))
        vectors=tuple(diagonal)+raw;cols=tuple(zip(*vectors));memo=AC.VectorMemo(m);rd=b.prior.rd.defs;td=b.prior.defs
        seen=set();features=[];extra=[]
        for i,v in enumerate(cols):
            m.pay('hs_cross_vector',len(v))
            if i>=4 and v not in {cols[j] for j in extra}:extra.append(i)
            if v not in {v0 for v0,_ in features}:features.append((v,arg(i)))
        def offer(p,v,known=None,ids=None):
            m.pay('hs_cross_alias',len(v));n0=4*n
            if len(set(v[:n0]))!=1:return None
            target=v[0];ys=v[n0:];out=[];offset=0
            for _,rs in groups:
                w=ys[offset:offset+len(rs)];offset+=len(rs)
                if len(set(w))!=1:return None
                out.append(w[0])
            if len(set(out))<2 or (v in seen and known is None):return None
            seen.add(v)
            if ids is None:
                ids=(0,1,2,3,*sorted(CD.used(p)-{0,1,2,3}));p=CD.remap(p,{z:i for i,z in enumerate(ids)})
            else:p=b.crosses[known]['scalar']
            chosen=tuple(ports[i] for i in ids)
            anchor=groups[0][1][0][0] if known is None else R.decode(b.crosses[known]['anchor'])
            if known is not None and target!=R.decode(b.crosses[known]['target']):return None
            origin=dict(problem=self.record,state=state_key(s),edges=paths,focus=focus,order=order,indices=ids,ports=chosen,groups=encgroups,
                target=R.encode(target),anchor=R.encode(anchor),outputs=[R.encode(y) for y in ys])
            prog=cross_program(arity,len(ids),p,anchor)
            funcs=tuple(U.Closure(arity,q) for q in chosen)
            try:
                self.sync()
                if any(self.vm.execute(prog,(funcs,*ctx))!=v0 for (ctx,_),v0 in zip(groups,out)):return None
            except Invalid:return None
            name=known or b.define_cross(m,p,len(ids),arity,anchor,target,origin);self.sync()
            # Construct a new relation on the remaining support. Do not drop
            # either input equation, and never assert equivalence from samples.
            expr=call(name,('tuple',*(lam(arity,q) for q in chosen)),*(arg(i) for i in order[:-1]))
            e=Edge(('cross',name,paths,s.active[focus]),(expr,D.literal(target)))
            if any(z.key==e.key or z.sides==e.sides for z in s.edges):return None
            b.emit(m,dict(kind='cross_binding',name=name,inherited=name in self.old,**origin))
            z=State(s.active,(*s.edges,e),s.restore,(*s.chain,dict(kind='cross',cross=name,edges=paths,focus=s.active[focus],local_focus=focus,order=order,ports=chosen)))
            b.emit(m,dict(kind='cross_reduced',parent=state_key(s),state=state_key(z),data=state_evidence(z)))
            return z
        if self.sections:
            for k in sorted(b.crosses,key=b.rank):
                d=b.crosses[k]
                if d['arity']!=arity:continue
                for ix in product(extra,repeat=d['ports']-4):
                    m.pay('hs_cross_rebind');ids=(0,1,2,3,*ix)
                    if len(set(ids))!=len(ids):yield None;continue
                    try:v=memo.eval(d['scalar'],tuple(cols[i] for i in ids),rd,td)
                    except Invalid:yield None;continue
                    z=offer(d['scalar'],v,k,ids);yield z
        # Generic projections on each relation's own incident pair, then
        # every arithmetic head/orientation on their observed vector sets.
        pairs=[[],[]]
        for i in range(2):
            ia,ib=2*i,2*i+1;ps=[call(k,arg(ia),arg(ib)) for k in b.prior.rd.rank(m,'projection')]
            ps.extend(app(h,arg(a),arg(c)) for h in HEADS for a,c in ((ia,ib),(ib,ia)))
            signature=set()
            for p in ps:
                try:v=memo.eval(p,cols,rd,td)
                except Invalid:yield None;continue
                if len(set(v[:4*n]))==1 and v not in signature:
                    signature.add(v);pairs[i].append((v,p))
                yield None
        for a,p in pairs[0]:
            for c,q in pairs[1]:
                for h in HEADS:
                    for vv,ww,pp,qq in ((a,c,p,q),(c,a,q,p)):
                        m.pay('hs_cross_compose')
                        try:v=memo.op(h,vv,ww)
                        except Invalid:yield None;continue
                        yield offer(app(h,pp,qq),v)
        # Generic scalar closure including every distinct observed feature.
        bank=D.VectorBank(m,vectors,tuple(p for _,p in features),rd)
        bank.op=memo.op
        for v,p in bank.stream():
            if p is not None:yield offer(p,v)
            yield None
    def expand_cross(self,s):
        m=self.m;options=[]
        for i,e in enumerate(s.edges):
            u=set().union(*(free(p) for p in e.sides))
            for f in s.edges[i+1:]:
                v=set().union(*(free(p) for p in f.sides))
                if len(u|v)<2:continue
                for focus in sorted(u&v):
                    shared=set(q for p in e.sides for q in numeric_nodes(p)) & set(q for p in f.sides for q in numeric_nodes(p))
                    overlap=sum(q[0] not in ('arg','literal') and focus in free(q) for q in shared)
                    options.append((-overlap,len(u|v),len(U.canon((e.sides,f.sides))),focus,e,f))
        options.sort(key=lambda q:q[:4]);jobs=[];offset=0
        for i,(_,width,size,focus,e,f) in enumerate(options):
            m.pay('hs_cross_offer');heapq.heappush(jobs,(offset,i,self.cross_option(s,(e,f),focus)));offset+=max(1,size*(width+1)*3)
        while jobs:
            m.pay('hs_cross_dispatch');cost,i,gen=heapq.heappop(jobs);before=m.paid
            try:z=next(gen)
            except (StopIteration,Invalid):yield None;continue
            heapq.heappush(jobs,(cost+m.paid-before+1,i,gen));yield z
    def expand(self,s):
        m=self.m;lanes={'section':self.expand_sections(s)};paid=Counter()
        if self.cross and self.coupled and len(s.active)>1:lanes['cross']=self.expand_cross(s)
        overlap=0
        if 'cross' in lanes:
            for i,e in enumerate(s.edges):
                a={q for p in e.sides for q in numeric_nodes(p) if q[0] not in ('literal','arg') and free(q)}
                for f in s.edges[i+1:]:
                    b={q for p in f.sides for q in numeric_nodes(p) if q[0] not in ('literal','arg') and free(q)}
                    m.pay('hs_identity_credit',1+len(a)+len(b));overlap=max(overlap,len(a&b))
        weights={'section':2,'cross':1+overlap}
        while lanes:
            m.pay('hs_construction_dispatch',len(lanes))
            # Direct section reduces unknowns; a joint projection proposes an
            # additional relation. Both have positive uncapped paid shares.
            k=min(lanes,key=lambda x:(Fraction(paid[x],weights[x]),x));before=m.paid
            try:r=next(lanes[k])
            except (StopIteration,Invalid):del lanes[k];yield None;continue
            paid[k]+=m.paid-before+1;yield r
    def stream(self):
        m=self.m;s=self.graph.initial()
        self.book.emit(m,dict(kind='initial',state=state_key(s),data=state_evidence(s)))
        agenda=[(0,0,0,s,self.expand(s))];serial=1;self.used_states.add(state_key(s))
        while agenda:
            m.pay('hs_state_dispatch');cost,depth,i,s,gen=heapq.heappop(agenda);before=m.paid
            try:z=next(gen)
            except (StopIteration,Invalid):yield None;continue
            heapq.heappush(agenda,(cost+Fraction(m.paid-before+1,1+self.graph.n-len(s.active)),depth,i,s,gen))
            if z is not None:
                k=state_key(z);m.pay('hs_state_alias')
                if k in self.used_states:yield None;continue
                self.used_states.add(k)
                if not z.edges:
                    # Unconstrained leftover coordinates get one deterministic
                    # in-domain default; no iteration over the domain.
                    try:
                        vals=tuple(self.graph.domains[i][0] if self.graph.domains[i][0] is not None else 0 for i in z.active)
                        witness=tuple(self.vm.execute(p,vals) for p in z.restore)
                        yield witness,z.chain
                    except Invalid:yield None
                elif z.active:
                    # A deeper state gets a proportional (finite) virtual
                    # priority lead. All earlier generators remain live.
                    depth=self.graph.n-len(z.active)
                    start=cost
                    heapq.heappush(agenda,(start,-depth,serial,z,self.expand(z)));serial+=1
            yield None

def proof(a,m,t,values):
    """Nested exists-intro + original elementary/scoped proof construction."""
    cur=t;frames=[]
    for v in values:
        m.pay('hs_witness_intro');payload=(Q.const(a,v),)
        member,body=C.checked_premises(a,m,cur,'exists-intro',payload)
        for sub in C.checked_premises(a,m,member,'integer-member',()):
            if U.scalar_eval(a,m,sub.args[0]) is not True:raise Invalid('membership')
        frames.append((cur,payload,member));cur=body
    if U.scalar_eval(a,m,cur.args[0]) is not True:raise Invalid('constraint candidate')
    p=U.ground_proof(a,m,cur)
    for t0,payload,member in reversed(frames):p=C.proof(a,t0,'exists-intro',payload,(U.ground_proof(a,m,member),p))
    C.replay(a,m,t,p);return p

def run(mission,book,cap,record='task',sections=True,coupled=True,cross=True):
    m=U.Meter(cap);a=O.Arena(m);start=len(book.events);old=set(book.sections)|set(book.crosses);old_sections=set(book.sections);old_crosses=set(book.crosses);tested=set();status='bounded'
    try:
        q=B.mission_task(a,mission);g=B.freeze_params(a,q.args[0],a.value(q.args[1]));t=C.task(a,g)
        graph=Hypergraph(a,m,g);book.emit(m,dict(kind='hypergraph',problem=record,**graph.evidence()))
        for r in Search(m,book,graph,record,old,sections,coupled,cross).stream():
            if r is None:continue
            ws,chain=r;m.pay('hs_root_attempt')
            if ws in tested:continue
            tested.add(ws)
            try:p=proof(a,m,t,ws)
            except Invalid:
                book.emit(m,dict(kind='root_rejected',values=[R.encode(v) for v in ws],chain=chain));book.credit(chain,False);continue
            root=a.pack(t);cert=a.pack(p);winner=dict(values=[R.encode(v) for v in ws],chain=chain,
                inherited_sections=sum(q.get('section') in old for q in chain),inherited_crosses=sum(q.get('cross') in old for q in chain))
            book.emit(m,dict(kind='certified',problem=record,winner=winner,task=root,proof=cert))
            book.credit(chain,True);status='certified';break
        else:status='exhausted'
    except U.Exhausted:status='bounded'
    except Invalid as ex:status='outside';reason=str(ex)
    r=dict(record=record,status=status,paid=m.paid,ledger=dict(sorted(m.count.items())),tested=len(tested),
           new_sections=len(set(book.sections)-old_sections),new_crosses=len(set(book.crosses)-old_crosses),events=book.events[start:])
    if status=='certified':r.update(winner=winner,task=root,proof=cert)
    if status=='outside':r['reason']=reason
    return r
