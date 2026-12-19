"""CP68: synthesize callable collection -> callable transformations.

No algebraic cancellation, denominator or polynomial rules. Enumerate graph
incidence ports, counterfactually equalize the root relation's incident values,
synthesize scalar projections that have observed diagonal invariance and actual
contrast, and lift them to functions over a collection of actual graph callables.
Existing acquired higher-order methods compete on those functions.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
import hashlib
from . import relational_discovery as D, universal_discovery as U
from . import base_objects as O, base_engine as B, reasoning as R, proof_rules as Q, scoped_proof as C
from .program_kernel import Invalid

arg,app,call,inv,lam=D.arg,D.app,D.call,D.invoke,D.lam
HEADS=D.HEADS
@dataclass(frozen=True)
class Bound:
    fn: object
    prefix: tuple
@dataclass
class Observed:
    fn: object
    cache: dict

def execute(m,p,args,defs,stack=()):
    m.pay('cd_instruction');op,*xs=p
    if op=='arg':
        if len(xs)!=1 or type(xs[0]) is not int or not 0<=xs[0]<len(args):raise Invalid('argument')
        return args[xs[0]]
    if op=='literal':
        v=R.decode(list(xs[0]));U.quote_number(m,v);return v
    if op=='named':
        if len(xs)!=1 or xs[0] not in defs or xs[0] in stack:raise Invalid('unknown/cyclic name')
        d=defs[xs[0]];return U.Closure(d['arity'],d['program'])
    if op=='lambda':
        n,q=xs
        if type(n) is not int or n<0:raise Invalid('lambda arity')
        return U.Closure(n,q)
    if op=='tuple':return tuple(execute(m,q,args,defs,stack) for q in xs)
    if op=='get':
        q,i=xs;v=execute(m,q,args,defs,stack)
        if not isinstance(v,tuple) or type(i) is not int or not 0<=i<len(v):raise Invalid('collection index')
        return v[i]
    if op=='bind':
        f,*ps=xs;fn=execute(m,f,args,defs,stack);vs=tuple(execute(m,q,args,defs,stack) for q in ps)
        if not isinstance(fn,U.Closure) or len(vs)>fn.arity:raise Invalid('bind arity')
        return Bound(fn,vs)
    if op=='apply':
        h,*ps=xs;return U.step(m,h,tuple(execute(m,q,args,defs,stack) for q in ps))
    if op=='invoke':
        f,*ps=xs;fn=execute(m,f,args,defs,stack);vs=tuple(execute(m,q,args,defs,stack) for q in ps)
        return invoke(m,fn,vs,defs,(*stack,f[1]) if f[0]=='named' else stack)
    raise Invalid('unknown collection instruction')

def invoke(m,fn,args,defs,stack=()):
    m.pay('cd_invoke')
    if isinstance(fn,Observed):
        if len(args)!=1:raise Invalid('observed arity')
        x=args[0];m.pay('cd_observation_lookup')
        if x not in fn.cache:fn.cache[x]=invoke(m,fn.fn,args,defs,stack)
        return fn.cache[x]
    if isinstance(fn,Bound):return invoke(m,fn.fn,(*fn.prefix,*args),defs,stack)
    if not isinstance(fn,U.Closure) or len(args)!=fn.arity:raise Invalid('callable arity')
    return execute(m,fn.body,args,defs,stack)

def scalar_eval(m,p,row,rd,td):
    m.pay('cd_scalar_instruction');op,*xs=p
    if op=='arg':return row[xs[0]]
    if op=='apply':
        h,*ps=xs;return U.step(m,h,tuple(scalar_eval(m,q,row,rd,td) for q in ps))
    if op=='invoke':
        f,*ps=xs
        if f[0]!='named' or f[1] not in rd:raise Invalid('scalar projection reference')
        d=rd[f[1]]
        return D.execute(m,d['program'],tuple(scalar_eval(m,q,row,rd,td) for q in ps),rd,(f[1],))
    if op=='project':
        k,*ps=xs;d=td[k]
        return scalar_eval(m,d['scalar'],tuple(scalar_eval(m,q,row,rd,td) for q in ps),rd,td)
    raise Invalid('scalar projection syntax')

def refs(p):
    if p[0]=='named':return (p[1],)
    if p[0]=='project':return (p[1],*tuple(n for q in p[2:] for n in refs(q)))
    return tuple(n for q in p[1:] if isinstance(q,tuple) for n in refs(q))
def used(p):
    if p[0]=='arg':return {p[1]}
    return set().union(*(used(q) for q in p[1:] if isinstance(q,tuple)))
def remap(p,indices):
    if p[0]=='arg':return arg(indices[p[1]])
    return tuple(remap(q,indices) if isinstance(q,tuple) else q for q in p)
def lift(p):
    """Generic closure conversion. No arithmetic interpretation."""
    op,*xs=p
    if op=='arg':return inv(('get',arg(0),xs[0]),arg(1))
    if op=='project':
        # A previously acquired collection transformer is an actual callable
        # that returns a callable. Its operands here are selected graph ports.
        k,*ps=xs
        if any(q[0]!='arg' for q in ps):raise Invalid('project port binding')
        selected=('tuple',*(('get',arg(0),q[1]) for q in ps))
        return inv(call(k,selected),arg(1))
    if op=='apply':return app(xs[0],*(lift(q) for q in xs[1:]))
    if op=='invoke':
        f,*ps=xs
        if f[0]!='named':raise Invalid('projection reference')
        return inv(f,*(lift(q) for q in ps))
    raise Invalid('lift syntax')
def transformer(p):
    # Receives a collection and returns a unary callable with captured ports.
    return ('bind',lam(2,lift(p)),arg(0))
def name(p,arity):return hashlib.sha256(U.canon(('collection',arity,p))).hexdigest()

class Book:
    def __init__(self):
        self.rd=D.Book();self.defs={};self.stats=Counter();self.events=[]
    def emit(self,m,event):
        m.pay('cd_event',1+len(U.canon(event))//64);self.events.append(event)
    def define(self,m,p,arity,origin):
        executable=transformer(p);k=name(p,arity)
        m.pay('cd_name',1+len(U.canon(executable))//32)
        if k not in self.defs:
            ds=tuple(dict.fromkeys(refs(p)))
            if any(n not in self.defs and n not in self.rd.defs for n in ds):raise Invalid('unbound collection dependency')
            d=dict(kind='collection',arity=1,ports=arity,scalar=p,program=executable,dependencies=ds,origin=origin)
            self.emit(m,dict(kind='transformer_defined',name=k,definition=d));self.defs[k]=d
        return k
    def rank(self,m):
        rows=[]
        for k,d in self.defs.items():
            m.pay('cd_rank');rows.append((Fraction(self.stats[k,'paid']+1,self.stats[k,'pass']+1),self.stats[k,'fail'],d['ports'],k))
        return [r[-1] for r in sorted(rows)]
    def observe(self,m,k,ok,cost):
        self.emit(m,dict(kind='transformer_observed',name=k,checked=ok,cost=cost))
        self.stats[k,'pass' if ok else 'fail']+=1;self.stats[k,'paid']+=cost
    def snapshot(self):return dict(rd=self.rd.snapshot(),definitions=self.defs,stats=[[k,t,v] for (k,t),v in sorted(self.stats.items())])

def incidence(a,m,graph):
    """All distinct numeric occurrence callables, root sides first.
    No denominator/factor/degree predicates. Stable preorder graph incidence.
    """
    if graph.body.op!='term/eq':raise Invalid('not equality relation')
    l,r=graph.body.args;ports=[((0,),l),((1,),r)];seen={l,r}
    for path,n in graph.vertices.items():
        m.pay('cd_incidence')
        if not path or n in seen:continue
        seen.add(n);ports.append((path,n))
    out=[]
    for path,n in ports:
        try:p=D.compile_vertex(a,m,n,graph.focus)
        except Invalid:continue
        out.append((path,p))
    if len(out)<2 or out[0][0]!=(0,) or out[1][0]!=(1,):raise Invalid('invalid root incidence')
    return tuple(out)

def equalized(rows):
    diagonal=[]
    for row in rows:
        for z in row[:2]:diagonal.append((z,z,*row[2:]))
    return tuple(diagonal)+tuple(rows)

def invariant(v,n):
    return len(set(v[:2*n]))==1 and any(x!=v[0] for x in v[2*n:])

def select(rows,indices):
    return tuple(tuple(row[i] for i in indices) for row in rows)
def encode_rows(rs):return [[R.encode(v) for v in row] for row in rs]
def graph_observe(m,ports,coords,rows):
    x=next(coords);m.pay('cd_probe')
    try:values=tuple(D.execute(m,p,(x,),{}) for _,p in ports)
    except Invalid:return
    rows.append((x,values))

class Search:
    def __init__(self,a,m,graph,book,record,old):
        self.a,self.m,self.graph,self.book,self.record,self.old=a,m,graph,book,record,old
        self.ports=incidence(a,m,graph);self.coords=D.coordinates();self.rows=[]
    def probe(self,n):
        while len(self.rows)<n:
            graph_observe(self.m,self.ports,self.coords,self.rows);yield None
    def report(self):
        self.book.emit(self.m,dict(kind='collection_observed',problem=self.record,ports=self.ports,
            rows=encode_rows([(x,*vs) for x,vs in self.rows])))
    def bind(self,p,v,rows,method_names,known=None):
        """A synthesized scalar relation becomes a collection transformer.
        An inherited higher-order method tests its graph callable. Every
        accepted method binding also re-executes the non-memoized program.
        """
        m=self.m;b=self.book;rd=b.rd.defs;td=b.defs
        xs=tuple(x for x,_ in rows);actual=tuple(vs for _,vs in rows);n=len(xs)
        if not invariant(v,n):return
        target=v[0];ys=v[2*n:]
        # Remove unused ports, but preserve the two incident root coordinates.
        ids=(0,1,*sorted(used(p)-{0,1}));p=remap(p,{z:i for i,z in enumerate(ids)})
        arity=len(ids);tprog=transformer(p)
        all_defs={**rd,**td}
        funcs=tuple(U.Closure(1,self.ports[i][1]) for i in ids)
        fn=execute(m,tprog,(funcs,),all_defs)
        observed=Observed(fn,dict(zip(xs,ys)))
        for method in method_names:
            d=rd[method];w=d['arity']-2
            if w<0 or w+4>n:continue
            anchors=xs[:w];before=m.paid
            try:
                ok=True
                for x,y in zip(xs[w:],ys[w:]):
                    m.pay('cd_method_check')
                    if execute(m,d['program'],(observed,y,*anchors),all_defs)!=x:ok=False;break
                if not ok:yield None;continue
                # Verify lifted callable against its exact precomputed graph
                # samples without cache, and all CP67 method observations.
                if any(invoke(m,fn,(x,),all_defs)!=y for x,y in zip(xs,ys)):raise Invalid('lift replay discrepancy')
                for x,y in zip(xs[w:],ys[w:]):
                    if execute(m,d['program'],(fn,y,*anchors),all_defs)!=x:raise Invalid('method replay discrepancy')
                value=execute(m,d['program'],(fn,target,*anchors),all_defs)
            except Invalid:yield None;continue
            origin=dict(problem=self.record,indices=ids,ports=tuple(self.ports[i] for i in ids),
                       rows=encode_rows([(x,*vs) for x,vs in rows]),target=R.encode(target),
                       outputs=[R.encode(y) for y in ys],method=method,anchors=[R.encode(x) for x in anchors],
                       value=R.encode(value))
            k=known if known is not None else b.define(m,p,arity,origin)
            # Reuse can be represented by a named call to old transformer.
            if known is not None:
                if arity!=td[k]['ports']:raise Invalid('reused port mismatch')
                b.observe(m,k,True,m.paid-before)
            b.emit(m,dict(kind='transformer_binding',name=k,problem=self.record,inherited=k in self.old,**{z:x for z,x in origin.items() if z!='problem'}))
            yield dict(value=value,lane='collection',transformer=k,method=method,inherited=k in self.old,
                       indices=ids,ports=origin['ports'],target=origin['target'],anchors=origin['anchors'])
    def lane(self,rows):
        m=self.m;b=self.book;rd=b.rd.defs;td=b.defs;n=len(rows)
        raw=tuple(vs for _,vs in rows);vectors=equalized(raw)
        seen=set();relation=[];features=[]
        for i in range(len(self.ports)):
            m.pay('cd_feature',len(vectors))
            v=tuple(row[i] for row in vectors)
            if v not in {x[0] for x in features}:features.append((v,arg(i)))
        # Candidate semantic alias is per observed context, not global.
        methods=b.rd.rank(m,'method')
        while not methods:
            m.pay('cd_method_wait');yield None;methods=b.rd.rank(m,'method')
        def offer(p,v,known=None):
            m.pay('cd_relation_alias',len(v))
            if not invariant(v,n) or v in seen:return
            seen.add(v);relation.append((v,p))
            yield from self.bind(p,v,rows,methods,known)
        def prior():
            for k in b.rank(m):
                d=td[k];extra=d['ports']-2
                for binding in product(range(2,len(self.ports)),repeat=extra):
                    m.pay('cd_binding_offer');ids=(0,1,*binding)
                    # Collection transformer operands must be distinct;
                    # repeated uses are expressible within the program.
                    if len(set(ids))!=len(ids):continue
                    # Preserve original port order during portable rebinding.
                    # If the stored collection is ordered differently, keep
                    # named-call wrapper rather than silently reordering.
                    p=('project',k,*(arg(i) for i in ids))
                    try:v=tuple(scalar_eval(m,p,row,rd,td) for row in vectors)
                    except Invalid:yield None;continue
                    # Named wrapper can be reused as an expression inside a
                    # larger learned transformer even if no method yet fits.
                    if invariant(v,n) and v not in seen:
                        # Bind the original transformer in its original
                        # collection order, independent of selected path order.
                        seen.add(v);relation.append((v,p))
                        yield from self.rebind(k,ids,v,rows,methods)
                    yield None
        def relations():
            # Existing acquired projectors are seeds; all primitive heads and
            # both incident orientations are explored too. No inverse table.
            for k in b.rd.rank(m,'projection'):
                p=call(k,arg(0),arg(1))
                try:v=tuple(scalar_eval(m,p,row,rd,td) for row in vectors)
                except Invalid:yield None;continue
                yield from offer(p,v);yield None
            for h in HEADS:
                for i,j in ((0,1),(1,0)):
                    p=app(h,arg(i),arg(j))
                    try:v=D.vector_op(m,h,tuple(z[i] for z in vectors),tuple(z[j] for z in vectors))
                    except Invalid:yield None;continue
                    yield from offer(p,v);yield None
            i=0
            while i<len(relation):
                a,p=relation[i]
                for z,q in features:
                    for h in HEADS:
                        for vv,ww,pp,qq in ((a,z,p,q),(z,a,q,p)):
                            m.pay('cd_compete')
                            try:v=D.vector_op(m,h,vv,ww)
                            except Invalid:yield None;continue
                            yield from offer(app(h,pp,qq),v);yield None
                i+=1
        def general():
            # General typed closure remains available if the invariant-first
            # lane cannot find a representation; no fixed depth/port cap.
            for v,p in D.VectorBank(m,vectors,tuple(q for _,q in features),{}).stream():
                if p is not None:yield from offer(p,v)
                yield None
        lanes={'relation':relations(),'prior':prior(),'general':general()};paid=Counter();turn=Counter()
        while lanes:
            m.pay('cd_projection_dispatch',len(lanes))
            # Proven prior transformations earn a bounded-by-evidence
            # preference, rather than excluding fresh synthesis.
            credit=1+sum(b.stats[k,'pass']+1 for k in td)
            lane=min(lanes,key=lambda x:(Fraction(paid[x]+1,credit if x=='prior' else 1),turn[x],x))
            before=m.paid
            try:r=next(lanes[lane])
            except (StopIteration,Invalid):del lanes[lane];continue
            paid[lane]+=m.paid-before+1;turn[lane]+=1;yield r
    def rebind(self,k,ids,v,rows,methods):
        m=self.m;b=self.book;rd=b.rd.defs;td=b.defs;n=len(rows)
        xs=tuple(x for x,_ in rows);ys=v[2*n:];target=v[0]
        defs={**rd,**td};funcs=tuple(U.Closure(1,self.ports[i][1]) for i in ids)
        fn=invoke(m,U.Closure(1,td[k]['program']),(funcs,),defs);obs=Observed(fn,dict(zip(xs,ys)))
        start=m.paid;passed=False
        for method in methods:
            d=rd[method];w=d['arity']-2
            if w<0 or w+4>n:continue
            anchors=xs[:w]
            try:
                if any(execute(m,d['program'],(obs,y,*anchors),defs)!=x for x,y in zip(xs[w:],ys[w:])):yield None;continue
                if any(invoke(m,fn,(x,),defs)!=y for x,y in zip(xs,ys)):raise Invalid('rebind replay discrepancy')
                if any(execute(m,d['program'],(fn,y,*anchors),defs)!=x for x,y in zip(xs[w:],ys[w:])):raise Invalid('rebind method discrepancy')
                value=execute(m,d['program'],(fn,target,*anchors),defs)
            except Invalid:yield None;continue
            b.observe(m,k,True,m.paid-start);passed=True
            origin=dict(indices=ids,ports=tuple(self.ports[i] for i in ids),rows=encode_rows([(x,*vs) for x,vs in rows]),
                target=R.encode(target),outputs=[R.encode(y) for y in ys],method=method,anchors=[R.encode(x) for x in anchors],value=R.encode(value))
            b.emit(m,dict(kind='transformer_binding',name=k,problem=self.record,inherited=k in self.old,**origin))
            yield dict(value=value,lane='collection',transformer=k,method=method,inherited=k in self.old,
                indices=ids,ports=origin['ports'],target=origin['target'],anchors=origin['anchors'])
        if not passed:b.observe(m,k,False,m.paid-start)
    def stream(self,feedback):
        yield from self.probe(7);self.report()
        jobs=[(0,self.lane(tuple(self.rows)))];serial=1;paid=Counter();seen_feedback=0
        while jobs:
            if feedback[0]>seen_feedback:
                yield from self.probe(len(self.rows)+1);self.report();seen_feedback+=1
                jobs.append((serial,self.lane(tuple(self.rows))));paid[serial]=min(paid[j] for j,_ in jobs[:-1]);serial+=1
            i=min(range(len(jobs)),key=lambda i:(paid[jobs[i][0]],jobs[i][0]));k,s=jobs[i];before=self.m.paid
            self.m.pay('cd_width_dispatch',len(jobs))
            try:r=next(s)
            except (StopIteration,Invalid):jobs.pop(i);continue
            paid[k]+=self.m.paid-before+1;yield r

def run(mission,book,cap,record='task',collections_lane=True):
    m=U.Meter(cap);a=O.Arena(m);status='bounded';old=set(book.defs);rd=book.rd;legacy=rd.legacy
    old_rd=set(rd.defs);old_legacy=set(legacy.defs)
    start=len(book.events);rs=len(rd.events);ls=len(legacy.events);partial=[0];fb=[0];rf=[0]
    tested=set();paid=Counter();slices=Counter();returns=Counter();prev=0;lanes={}
    try:
        q=B.mission_task(a,mission);g=B.freeze_params(a,q.args[0],a.value(q.args[1]));t=C.task(a,g)
        graph=U.Graph(a,m,g)
        lanes=dict(relational=D.relation_lane(a,m,graph,rd,record,old_rd,rf),
                   structure=U.local_route(a,m,graph,legacy,t,partial,old_legacy,record),
                   forward=U.forward_route(a,m,graph,legacy))
        if collections_lane:lanes['collection']=Search(a,m,graph,book,record,old).stream(fb)
        while lanes:
            m.pay('cd_dispatch',len(lanes))
            lane=min(lanes,key=lambda x:(Fraction(paid[x]+1,returns[x]+1),slices[x],x));before=m.paid
            try:c=next(lanes[lane])
            except (StopIteration,Invalid):del lanes[lane];continue
            slices[lane]+=1
            if lane=='structure':returns[lane]+=partial[0]-prev;prev=partial[0]
            if c is not None:
                v=c['value'];m.pay('cd_root_attempt')
                if v not in tested:
                    tested.add(v)
                    try:U.trial_body(a,m,t,v);p=U.witness_proof(a,m,t,v)
                    except Invalid:
                        p=None
                        if c['lane']=='collection':fb[0]+=1
                        if c['lane']=='relational':rf[0]+=1
                    if p is not None:
                        winner=dict(c,value=R.encode(v));root=a.pack(t);cert=a.pack(p)
                        book.emit(m,dict(kind='certified',problem=record,winner=winner,task=root,proof=cert))
                        status='certified';break
            paid[lane]+=m.paid-before
        if status!='certified':status='exhausted'
    except U.Exhausted:status='bounded'
    except Invalid as ex:status='outside';reason=str(ex)
    r=dict(record=record,status=status,paid=m.paid,ledger=dict(sorted(m.count.items())),tested=len(tested),
           partial_edges=partial[0],new_transformers=len(set(book.defs)-old),
           new_definitions=len(set(rd.defs)-old_rd),legacy_definitions=len(set(legacy.defs)-old_legacy),
           inherited_names=len(old),events=book.events[start:],rd_events=rd.events[rs:],legacy_events=legacy.events[ls:])
    if status=='certified':r.update(winner=winner,task=root,proof=cert)
    if status=='outside':r['reason']=reason
    return r

def import_rd(data):
    b=D.Book();b.defs={k:dict(d,program=U.tupleize(d['program'])) for k,d in data['definitions'].items()}
    b.stats.update({(k,t):v for k,t,v in data['stats']})
    l=data['legacy'];b.legacy.defs={k:dict(d,program=U.tupleize(d['program']),shape=U.tupleize(d['shape'])) for k,d in l['definitions'].items()}
    b.legacy.observations.update({(k,t):v for k,t,v in l['observations']})
    return b
def import_book(data):
    b=Book();b.rd=import_rd(data['rd']);b.defs={k:dict(d,scalar=U.tupleize(d['scalar']),program=U.tupleize(d['program'])) for k,d in data['definitions'].items()}
    b.stats.update({(k,t):v for k,t,v in data['stats']});return b
