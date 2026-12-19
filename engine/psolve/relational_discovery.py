"""CP67: observation-guided synthesis of callable relational programs.

No equation-specific inverses, coefficients, elimination or polynomial rules.
A graph projection is synthesized over incident numeric values. Programs
consume that projection as an actual callable, not its source-specific
literal results. Exact root proof is required independently of observations.
"""
from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction
import hashlib
from . import universal_discovery as U
from . import base_objects as O, base_engine as B, reasoning as R, elementary as E
from . import proof_rules as Q, scoped_proof as C
from .program_kernel import Invalid

HEADS=tuple(h for h,s in E.SIGNATURES.items() if s==('NN','N'))
arg, app, call=U.arg,U.app,U.call
def literal(v):return ('literal',U.tupleize(R.encode(v)))
def invoke(f,*xs):return ('invoke',f,*xs)
def lam(n,p):return ('lambda',n,p)
def num(m,x):U.quote_number(m,x);return x

def execute(m,p,args,defs,stack=()):
    m.pay('rd_instruction');op,*xs=p
    if op=='literal':
        if len(xs)!=1:raise Invalid('literal arity')
        return num(m,R.decode(list(xs[0])))
    if op=='arg':
        if len(xs)!=1 or type(xs[0]) is not int or not 0<=xs[0]<len(args):raise Invalid('argument')
        return args[xs[0]]
    if op=='named':
        if len(xs)!=1 or xs[0] not in defs or xs[0] in stack:raise Invalid('foreign/cyclic name')
        d=defs[xs[0]];return U.Closure(d['arity'],d['program'])
    if op=='lambda':
        n,q=xs
        if type(n) is not int or n<0:raise Invalid('lambda arity')
        return U.Closure(n,q)
    if op=='apply':
        h,*ps=xs;return U.step(m,h,tuple(execute(m,q,args,defs,stack) for q in ps))
    if op=='invoke':
        f,*ps=xs;fn=execute(m,f,args,defs,stack)
        if not isinstance(fn,U.Closure) or fn.arity!=len(ps):raise Invalid('callable/arity')
        values=tuple(execute(m,q,args,defs,stack) for q in ps)
        return execute(m,fn.body,values,defs,(*stack,f[1]) if f[0]=='named' else stack)
    raise Invalid('unknown relational instruction')

def compile_vertex(a,m,n,focus):
    """Compile any scalar occurrence to a callable from the original syntax.
    This is not a symbolic simplifier; the graph's primitive heads are retained.
    """
    m.pay('rd_graph_compile')
    if n is focus:return arg(0)
    if n.op=='term/const':return literal(Q.literal(a,n))
    if n.op[5:] not in HEADS:raise Invalid('non-numeric occurrence')
    return app(n.op[5:],*(compile_vertex(a,m,c,focus) for c in n.args))

def program_name(kind,arity,p):
    return hashlib.sha256(U.canon((kind,arity,p))).hexdigest()

def deps(p):
    if p[0]=='literal':return ()
    if p[0]=='named':return (p[1],)
    return tuple(n for q in p[1:] if isinstance(q,tuple) for n in deps(q))

class Book:
    def __init__(self):
        self.defs={};self.stats=Counter();self.events=[];self.legacy=U.Book()
    def emit(self,m,event):
        m.pay('rd_event',1+len(U.canon(event))//64);self.events.append(event)
    def define(self,m,kind,arity,p,origin):
        m.pay('rd_name',1+len(U.canon(p))//32);k=program_name(kind,arity,p)
        if k not in self.defs:
            ds=tuple(dict.fromkeys(deps(p)))
            if any(n not in self.defs for n in ds):raise Invalid('unknown definition dependency')
            d=dict(kind=kind,arity=arity,program=p,dependencies=ds,origin=origin)
            self.emit(m,dict(kind='defined',name=k,definition=d));self.defs[k]=d
        return k
    def rank(self,m,kind):
        rows=[]
        for k,d in self.defs.items():
            m.pay('rd_library_scan')
            if d['kind']==kind:
                rows.append((Fraction(self.stats[k,'paid']+1,self.stats[k,'pass']+1),self.stats[k,'fail'],-self.stats[k,'pass'],k))
        m.pay('rd_rank',len(rows));return tuple(z[-1] for z in sorted(rows))
    def observe(self,m,k,ok,cost):
        self.emit(m,dict(kind='observed',name=k,checked=ok,cost=cost))
        self.stats[k,'pass' if ok else 'fail']+=1;self.stats[k,'paid']+=cost
    def snapshot(self):
        return dict(definitions=self.defs,stats=[[k,t,v] for (k,t),v in sorted(self.stats.items())],legacy=self.legacy.snapshot())

def vector_op(m,h,x,y):
    m.pay('rd_vector_op',len(x))
    cache={};out=[]
    for a,b in zip(x,y):
        m.pay('rd_scalar_memo')
        if (a,b) not in cache:cache[a,b]=U.step(m,h,(a,b))
        out.append(cache[a,b])
    return tuple(out)

def vector_eval(m,p,rows,defs):
    m.pay('rd_vector_eval',len(rows))
    return tuple(execute(m,p,r,defs) for r in rows)

class VectorBank:
    """Bottom-up typed expression closure with target-relation joins.
    All approved heads and orientations compete; no inverse operation map.
    Target joins generate h(desired,A) and look up equal observed vectors B,
    then test all possible scalar constructors on A,B in both orders.
    """
    def __init__(self,m,rows,seeds,defs,target=None,fn=False):
        self.m,self.rows,self.seeds,self.defs,self.target,self.fn=m,rows,seeds,defs,target,fn
        self.reg=[];self.index={};self.wait=defaultdict(list);self.tried=set();self.memo={};self.probes={}
    def op(self,h,x,y):
        self.m.pay('rd_vector_memo')
        key=(h,x,y)
        if key not in self.memo:self.memo[key]=vector_op(self.m,h,x,y)
        return self.memo[key]
    def combine(self,i,j,head):
        x,p=self.reg[i];y,q=self.reg[j]
        return self.op(head,x,y),app(head,p,q)
    def join_pair(self,i,j):
        if (i,j) in self.tried:return
        self.tried.add((i,j));self.m.pay('rd_target_join')
        for h in HEADS:
            for x,y in ((i,j),(j,i)):
                try:v,p=self.combine(x,y,h)
                except Invalid:continue
                if v==self.target:yield v,p
    def add(self,v,p):
        m=self.m;m.pay('rd_vector_alias',len(v))
        if any(type(x) not in (int,Fraction) for x in v):return
        if v==self.target:yield v,p
        if v in self.index:return
        i=len(self.reg);self.index[v]=i;self.reg.append((v,p));yield v,p
        if self.target is None:return
        for j in self.wait.pop(v,()):
            yield from self.join_pair(i,j)
        needs=set()
        for h in HEADS:
            for a,b in ((self.target,v),(v,self.target)):
                try:need=self.op(h,a,b)
                except Invalid:continue
                if need in needs:continue
                needs.add(need)
                if need in self.index:yield from self.join_pair(i,self.index[need])
                else:
                    m.pay('rd_target_index');self.wait[need].append(i)
    def stream(self):
        m=self.m
        for p in self.seeds:
            try:
                if self.fn and p[0]=='invoke' and p[1]==arg(0) and p[2][0]=='arg':
                    x=self.rows[0][p[2][1]];m.pay('rd_probe_cache')
                    if x not in self.probes:self.probes[x]=execute(m,p,self.rows[0],self.defs)
                    v=(self.probes[x],)*len(self.rows)
                else:v=vector_eval(m,p,self.rows,self.defs)
            except Invalid:yield None,None;continue
            yield from self.add(v,p)
        i=0
        while i<len(self.reg):
            if self.fn:
                # Graph function application itself is a competing typed
                # constructor. Its argument can be any synthesized program.
                p=invoke(arg(0),self.reg[i][1])
                try:
                    out=[];fn=self.rows[0][0]
                    for x in self.reg[i][0]:
                        m.pay('rd_probe_cache')
                        if x not in self.probes:self.probes[x]=execute(m,fn.body,(x,),self.defs)
                        out.append(self.probes[x])
                    v=tuple(out)
                except Invalid:yield None,None
                else:yield from self.add(v,p)
                # A discovered higher-order method is itself eligible as an
                # operator on a synthesized target, not just a fixed shortcut.
                for k,d in tuple(self.defs.items()):
                    m.pay('rd_named_offer')
                    if d['kind']!='method' or d['arity']>len(self.rows[0]):continue
                    p=call(k,arg(0),self.reg[i][1],*(arg(j) for j in range(2,d['arity'])))
                    try:v=vector_eval(m,p,self.rows,self.defs)
                    except Invalid:yield None,None;continue
                    yield from self.add(v,p)
            for j in range(i+1):
                for a,b in ((i,j),(j,i)) if j!=i else ((i,i),):
                    for h in HEADS:
                        m.pay('rd_enumerate')
                        try:v,p=self.combine(a,b,h)
                        except Invalid:yield None,None;continue
                        yield from self.add(v,p)
                        yield None,None
                    if not self.fn:
                        for k,d in tuple(self.defs.items()):
                            m.pay('rd_named_offer')
                            if d['kind']!='projection':continue
                            p=call(k,self.reg[a][1],self.reg[b][1])
                            try:v=vector_eval(m,p,self.rows,self.defs)
                            except Invalid:yield None,None;continue
                            yield from self.add(v,p)
            i+=1

def coordinates():
    # Counterfactual observations, never membership/domain search.
    yield 0
    i=1
    while True:yield i;yield -i;i+=1

def sample_pair(m,left,right,n=7):
    rows=[]
    for x in coordinates():
        m.pay('rd_probe')
        try:l=execute(m,left,(x,),{});r=execute(m,right,(x,),{})
        except Invalid:continue
        rows.append((x,l,r))
        if len(rows)>=n:return rows

def projection_evidence(m,p,rows,diagonal,defs=None):
    defs={} if defs is None else defs
    v=vector_eval(m,p,tuple((x,x) for x in diagonal),defs)
    if len(set(v))!=1:raise Invalid('nonconstant diagonal')
    ys=vector_eval(m,p,tuple((l,r) for x,l,r in rows),defs)
    if all(y==v[0] for y in ys):raise Invalid('degenerate projection')
    return v[0],ys

def projector_stream(m,book,rows,record,old):
    vals=[]
    for _,l,r in rows:
        for v in (l,r):
            m.pay('rd_diagonal')
            if v not in vals:vals.append(v)
    if len(vals)<2:return
    # All observed numeric incident values are eligible diagonal probes.
    diagonal=tuple(vals)
    seen=set()
    def offer(p,k=None):
        try:target,ys=projection_evidence(m,p,rows,diagonal,book.defs)
        except Invalid:return None
        # Relative sampled alias, not a globally asserted equivalence.
        sig=(target,ys);m.pay('rd_projection_alias',len(ys))
        if sig in seen:return None
        seen.add(sig)
        if k is None:
            k=book.define(m,'projection',2,p,dict(problem=record,diagonal=[R.encode(v) for v in diagonal],
                rows=[[R.encode(z) for z in row] for row in rows],target=R.encode(target),outputs=[R.encode(y) for y in ys]))
        book.emit(m,dict(kind='projection_binding',name=k,problem=record,inherited=k in old,
            diagonal=[R.encode(v) for v in diagonal],rows=[[R.encode(z) for z in row] for row in rows],
            target=R.encode(target),outputs=[R.encode(y) for y in ys]))
        return k,target,ys
    for k in book.rank(m,'projection'):
        r=offer(book.defs[k]['program'],k);yield r
    # Diagonal and actual observations share one vector bank. Any scalar
    # program with empirical diagonal invariance and actual contrast may bind.
    points=tuple((v,v) for v in diagonal)+tuple((l,r) for _,l,r in rows)
    n=len(diagonal)
    for v,p in VectorBank(m,points,(arg(0),arg(1)),book.defs).stream():
        if p is None or len(set(v[:n]))!=1 or all(x==v[0] for x in v[n:]):yield None;continue
        yield offer(p)

def fit_record(xs,ys):
    return [[R.encode(x),R.encode(y)] for x,y in zip(xs,ys)]
def check_method(m,book,p,fn,anchors,xs,ys):
    for x,y in zip(xs,ys):
        m.pay('rd_method_check')
        if execute(m,p,(fn,y,*anchors),book.defs)!=x:return False
    return True

def used_arity(p):
    if p[0]=='arg':return p[1]+1
    if p[0] in ('named','literal'):return 0
    return max((used_arity(q) for q in p[1:] if isinstance(q,tuple)),default=0)

def method_stream(m,book,left,right,rows,projection,record,old):
    name,target,ys=projection
    # Projector is executable, and given to candidate method as a value.
    fn=U.Closure(1,call(name,left,right))
    xs=tuple(x for x,_,_ in rows)
    # Different arities compete through observed cost; new anchors are not a
    # mathematical feature. Start two and progressively offer wider views.
    inherited=set()
    for k in book.rank(m,'method'):
        d=book.defs[k];w=d['arity']-2
        if w<0 or w+4>len(xs):continue
        anchors=xs[:w];before=m.paid
        try:
            ok=check_method(m,book,d['program'],fn,anchors,xs[w:],ys[w:])
            if ok:v=execute(m,d['program'],(fn,target,*anchors),book.defs)
        except Invalid:ok=False
        book.observe(m,k,ok,m.paid-before)
        if ok:
            inherited.add((k,w))
            book.emit(m,dict(kind='method_binding',name=k,projector=name,problem=record,inherited=k in old,
                function=fn.body,anchors=[R.encode(x) for x in anchors],
                checks=fit_record(xs[w:],ys[w:]),target=R.encode(target),value=R.encode(v)))
            yield dict(value=v,lane='relational',method=k,projector=name,inherited=k in old,program=d['program'],
                       function=fn.body,anchors=[R.encode(x) for x in anchors],target=R.encode(target))
        else:yield None
    # Each width is a lazy competitor. At least 2 fit and 2 unseen confirmation
    # rows are needed to distinguish a single-point fit from a reusable method.
    streams=[]
    def synth(w):
        anchors=xs[:w];fit_x=xs[w:-2];fit_y=ys[w:-2];checks_x=xs[-2:];checks_y=ys[-2:]
        samples=tuple((fn,y,*anchors) for y in fit_y)
        seeds=[arg(1)]
        for i in range(w):
            seeds.extend((arg(i+2),invoke(arg(0),arg(i+2))))
        seen=set()
        for vv,p in VectorBank(m,samples,seeds,book.defs,target=fit_x,fn=True).stream():
            if p is None or vv!=fit_x or p in seen:yield None;continue
            seen.add(p)
            try:
                if not check_method(m,book,p,fn,anchors,checks_x,checks_y):yield None;continue
                value=execute(m,p,(fn,target,*anchors),book.defs)
            except Invalid:yield None;continue
            arity=max(2,used_arity(p));compact=xs[:arity-2]
            # Check all unused anchor coordinates as extra observations, so
            # content addressing does not retain irrelevant fixed ports.
            try:
                if not check_method(m,book,p,fn,compact,xs[arity-2:],ys[arity-2:]):yield None;continue
            except Invalid:yield None;continue
            k=book.define(m,'method',arity,p,dict(problem=record,projector=name,
                function=fn.body,anchors=[R.encode(x) for x in compact],
                fit=fit_record(xs[arity-2:-2],ys[arity-2:-2]),confirmation=fit_record(checks_x,checks_y)))
            book.emit(m,dict(kind='method_binding',name=k,projector=name,problem=record,inherited=k in old,
                function=fn.body,anchors=[R.encode(x) for x in compact],
                checks=fit_record(xs[arity-2:],ys[arity-2:]),target=R.encode(target),value=R.encode(value)))
            yield dict(value=value,lane='relational',method=k,projector=name,inherited=k in old,program=p,
                       function=fn.body,anchors=[R.encode(x) for x in compact],target=R.encode(target))
    for w in range(len(xs)-3):
        m.pay('rd_width_offer')
        streams.append([0,w,synth(w)])
    # Equal paid virtual time amongst anchor-width competitors, with a
    # deterministic tie preference for the two-anchor starting observation.
    while streams:
        m.pay('rd_width_dispatch',len(streams))
        i=min(range(len(streams)),key=lambda i:(streams[i][0],abs(streams[i][1]-2),streams[i][1]))
        s=streams[i];before=m.paid
        try:r=next(s[2])
        except (StopIteration,Invalid):streams.pop(i);continue
        s[0]+=m.paid-before+1;yield r

def relation_lane(a,m,graph,book,record,old,feedback):
    if graph.body.op!='term/eq':return
    l,r=graph.body.args
    left=compile_vertex(a,m,l,graph.focus);right=compile_vertex(a,m,r,graph.focus)
    coords=coordinates();rows=[]
    def probe():
        x=next(coords);m.pay('rd_probe')
        try:l=execute(m,left,(x,),{});r=execute(m,right,(x,),{})
        except Invalid:return
        rows.append((x,l,r))
    def report():
        book.emit(m,dict(kind='observed_graph',problem=record,left=left,right=right,
                         rows=[[R.encode(v) for v in row] for row in rows]))
    while len(rows)<7:
        probe();yield None
    report()
    jobs=[[0,0,projector_stream(m,book,tuple(rows),record,old),'projection',1,tuple(rows)]]
    serial=1;widened=0
    # Projector synthesis and generated method-search jobs compete under the
    # same resource meter; no fixed number of methods or projections.
    while jobs:
        # A method that fits its counterfactuals but fails the actual root
        # is evidence to purchase an additional independent observation.
        # Widen without discarding earlier search jobs or fixing a maximum.
        if feedback[0]>widened:
            n=len(rows)
            while len(rows)==n:probe();yield None
            report();widened+=1
            jobs.append([min(j[0] for j in jobs),serial,projector_stream(m,book,tuple(rows),record,old),'projection',1,tuple(rows)]);serial+=1
        m.pay('rd_relation_dispatch',len(jobs))
        i=min(range(len(jobs)),key=lambda i:(jobs[i][0],jobs[i][1]))
        j=jobs[i];before=m.paid
        try:r=next(j[2])
        except (StopIteration,Invalid):jobs.pop(i);continue
        actual=m.paid-before+1
        j[0]+=actual*j[4]
        if j[3]=='projection':
            if r is not None:
                # New jobs enter at the current virtual frontier, so endlessly
                # creating new projections cannot starve existing jobs.
                size=len(U.canon(book.defs[r[0]]['program']))
                jobs.append([j[0],serial,method_stream(m,book,left,right,j[5],r,record,old),'method',max(1,size//32),j[5]]);serial+=1
                # Every opened projection incurs subsequent method-search
                # cost. Price exploration using the actual downstream cost
                # accumulated by launched methods, rather than flood jobs.
                j[4]=1+sum(1 for job in jobs if job[3]=='method')
            
            yield None
        else:
            # Charge a virtual scheduling quote (not a paid unit) to the
            # generator whose proposal created this live evaluation.
            for job in jobs:
                if job[3]=='projection':job[0]+=actual//2
            yield r

def run(mission,book,cap,record='task',relational=True,legacy=True):
    m=U.Meter(cap);a=O.Arena(m);status='bounded';old=set(book.defs)
    old_legacy=set(book.legacy.defs);start=len(book.events);ls=len(book.legacy.events);partial=[0]
    tested=set();paid=Counter();returns=Counter();slices=Counter();prev=0;lanes={};feedback=[0]
    try:
        q=B.mission_task(a,mission);g=B.freeze_params(a,q.args[0],a.value(q.args[1]));t=C.task(a,g)
        graph=U.Graph(a,m,g)
        if relational:lanes['relational']=relation_lane(a,m,graph,book,record,old,feedback)
        if legacy:
            lanes.update(structure=U.local_route(a,m,graph,book.legacy,t,partial,old_legacy,record),
                         forward=U.forward_route(a,m,graph,book.legacy))
        while lanes:
            m.pay('rd_dispatch',len(lanes))
            lane=min(lanes,key=lambda x:(Fraction(paid[x]+1,returns[x]+1),slices[x],x))
            before=m.paid
            try:c=next(lanes[lane])
            except (StopIteration,Invalid):del lanes[lane];continue
            slices[lane]+=1
            if lane=='structure':returns[lane]+=partial[0]-prev;prev=partial[0]
            if c is not None:
                v=c['value'];m.pay('rd_root_attempt')
                if v not in tested:
                    tested.add(v)
                    try:U.trial_body(a,m,t,v);p=U.witness_proof(a,m,t,v)
                    except Invalid:
                        p=None
                        if c['lane']=='relational':feedback[0]+=1
                    if p is not None:
                        winner=dict(c,value=R.encode(v));root=a.pack(t);cert=a.pack(p)
                        book.emit(m,dict(kind='certified',problem=record,winner=winner,task=root,proof=cert))
                        status='certified';break
            paid[lane]+=m.paid-before
        if status!='certified':status='exhausted'
    except U.Exhausted:status='bounded'
    except Invalid as ex:status='outside';reason=str(ex)
    r=dict(record=record,status=status,paid=m.paid,ledger=dict(sorted(m.count.items())),tested=len(tested),
           partial_edges=partial[0],new_definitions=len(set(book.defs)-old),legacy_definitions=len(set(book.legacy.defs)-old_legacy),
           inherited_names=len(old),events=book.events[start:],legacy_events=book.legacy.events[ls:])
    if status=='certified':r.update(winner=winner,task=root,proof=cert)
    if status=='outside':r['reason']=reason
    return r
