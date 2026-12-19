"""CP69: shared vector algebra, paid search portfolio, callable method synthesis.

Projection evidence is empirical; the original proof checker is authoritative.
No algebra-specific factor/denominator predicates or inverse formula templates.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
import heapq
from . import collection_discovery as CD, relational_discovery as D, universal_discovery as U
from . import base_objects as O, base_engine as B, reasoning as R, scoped_proof as C
from .program_kernel import Invalid

arg,app,call,inv=CD.arg,CD.app,CD.call,CD.inv
HEADS=CD.HEADS

class Book(CD.Book):
    def __init__(self):
        super().__init__();self.methods={};self.utility=Counter();self.lane_wins=Counter()
    def all_defs(self):
        return {**self.rd.defs,**self.defs,**self.methods}
    def method_names(self,m):
        ds=self.all_defs();out=[]
        for k,d in ds.items():
            m.pay('ac_method_rank')
            if d['kind'] in ('method','collection_method'):out.append(k)
        return tuple(sorted(out,key=self.order))
    def order(self,k):
        u=self.utility
        return (-Fraction(1+u[k,'proof'],2+u[k,'trial']),Fraction(1+u[k,'cost'],1+u[k,'proof']),k)
    def define_method(self,m,p,arity,origin):
        k=D.program_name('collection_method',arity,p);m.pay('ac_method_name',1+len(U.canon(p))//32)
        if k not in self.methods:
            deps=tuple(dict.fromkeys(D.deps(p)));ds=self.all_defs()
            if any(z not in ds for z in deps):raise Invalid('unbound method dependency')
            d=dict(kind='collection_method',arity=arity,program=p,dependencies=deps,origin=origin)
            self.emit(m,dict(kind='collection_method_defined',name=k,definition=d));self.methods[k]=d
        return k
    def account(self,c,passed,cost):
        for k in (c['transformer'],c['method']):
            self.utility[k,'trial']+=1;self.utility[k,'proof']+=int(passed);self.utility[k,'cost']+=cost
    def reject(self,m,c,cost):
        self.emit(m,dict(kind='proof_utility',names=(c['transformer'],c['method']),checked=False,cost=cost,value=R.encode(c['value'])))
        self.account(c,False,cost)
    def snapshot(self):
        return dict(**super().snapshot(),methods=self.methods,utility=[[k,t,v] for (k,t),v in sorted(self.utility.items())],lane_wins=dict(self.lane_wins))

def import_book(data):
    b=Book();c=CD.import_book(data);b.rd,b.defs,b.stats=c.rd,c.defs,c.stats
    b.methods={k:dict(d,program=U.tupleize(d['program'])) for k,d in data.get('methods',{}).items()}
    b.utility.update({(k,t):v for k,t,v in data.get('utility',[])});b.lane_wins.update(data.get('lane_wins',{}))
    return b

class VectorMemo:
    """Memoize exact numeric vector operations as well as undefined results.
    Cache keys are observational values, never the hidden witness."""
    def __init__(self,m):self.m=m;self.ops={};self.programs={}
    def op(self,h,x,y):
        self.m.pay('ac_vector_lookup')
        key=(h,x,y)
        if key not in self.ops:
            try:self.ops[key]=D.vector_op(self.m,h,x,y)
            except Invalid:self.ops[key]=None
        v=self.ops[key]
        if v is None:raise Invalid('undefined vector')
        return v
    def eval(self,p,columns,rd,td):
        self.m.pay('ac_vector_program')
        op,*xs=p
        if op=='arg':return columns[xs[0]]
        key=(p,columns)
        if key in self.programs:
            v=self.programs[key]
            if v is None:raise Invalid('undefined vector program')
            return v
        try:
            if op=='apply':v=self.op(xs[0],*(self.eval(q,columns,rd,td) for q in xs[1:]))
            elif op=='invoke' and xs[0][0]=='named':
                v=self.eval(rd[xs[0][1]]['program'],tuple(self.eval(q,columns,rd,td) for q in xs[1:]),rd,td)
            elif op=='project':
                v=self.eval(td[xs[0]]['scalar'],tuple(self.eval(q,columns,rd,td) for q in xs[1:]),rd,td)
            else:raise Invalid('scalar vector syntax')
        except Invalid:self.programs[key]=None;raise
        self.programs[key]=v;return v

class MethodBank(D.VectorBank):
    """Original generic target-vector join, now over actual captured callables.
    The function and numeric target are arguments, not syntax-specific constants.
    Each callable application can use any synthesized scalar argument."""
    def __init__(self,m,rows,seeds,defs,target):
        super().__init__(m,rows,seeds,defs,target=target,fn=True)
    def evaluate(self,p):
        self.m.pay('ac_method_vector',len(self.rows))
        return tuple(CD.execute(self.m,p,r,self.defs) for r in self.rows)
    def invoke_vector(self,v):
        m=self.m;out=[];fn=self.rows[0][0]
        for x in v:
            m.pay('ac_method_probe')
            if x not in self.probes:self.probes[x]=CD.invoke(m,fn,(x,),self.defs)
            out.append(self.probes[x])
        return tuple(out)
    def stream(self):
        m=self.m
        for p in self.seeds:
            try:
                if p[0]=='invoke' and p[1]==arg(0) and p[2][0]=='arg':
                    v=self.invoke_vector(tuple(r[p[2][1]] for r in self.rows))
                else:v=self.evaluate(p)
            except Invalid:yield None,None;continue
            yield from self.add(v,p)
        i=0
        while i<len(self.reg):
            v,p=self.reg[i]
            try:vv=self.invoke_vector(v)
            except Invalid:yield None,None
            else:yield from self.add(vv,inv(arg(0),p))
            for k,d in tuple(self.defs.items()):
                m.pay('ac_method_named')
                if d['kind'] not in ('method','collection_method') or d['arity']>len(self.rows[0]):continue
                q=call(k,arg(0),p,*(arg(j) for j in range(2,d['arity'])))
                try:vv=self.evaluate(q)
                except Invalid:yield None,None;continue
                yield from self.add(vv,q)
            for j in range(i+1):
                for a,b in ((i,j),(j,i)) if i!=j else ((i,i),):
                    for h in HEADS:
                        m.pay('ac_method_enumerate')
                        try:vv,q=self.combine(a,b,h)
                        except Invalid:yield None,None;continue
                        yield from self.add(vv,q);yield None,None
            i+=1

class SharedBank(D.VectorBank):
    def __init__(self,m,rows,seeds,memo):
        super().__init__(m,rows,seeds,{});self.shared=memo
    def op(self,h,x,y):return self.shared.op(h,x,y)

class Search(CD.Search):
    def __init__(self,a,m,graph,book,record,old,old_methods,synthesis=True):
        super().__init__(a,m,graph,book,record,old)
        self.old_methods=old_methods;self.synthesis=synthesis
    def fit(self,p,fn,anchors,xs,ys,defs):
        for x,y in zip(xs,ys):
            self.m.pay('ac_method_check')
            if CD.execute(self.m,p,(fn,y,*anchors),defs)!=x:return False
        return True
    def context(self,p,v,rows,known=None,ids=None):
        xs=tuple(x for x,_ in rows);n=len(xs);ys=v[2*n:]
        if ids is None:
            ids=(0,1,*sorted(CD.used(p)-{0,1}));p=CD.remap(p,{z:i for i,z in enumerate(ids)})
        # p is the compact stored scalar expression, not a problem-specific AST.
        ports=tuple(self.ports[i] for i in ids);defs=self.book.all_defs()
        fn=CD.execute(self.m,CD.transformer(p),(tuple(U.Closure(1,q) for _,q in ports),),defs)
        obs=CD.Observed(fn,dict(zip(xs,ys)))
        return dict(scalar=p,ids=ids,ports=ports,fn=fn,obs=obs,xs=xs,ys=ys,target=v[0],rows=rows,known=known)
    def evidence(self,c,method,anchors,value):
        return dict(problem=self.record,indices=c['ids'],ports=c['ports'],
            rows=CD.encode_rows([(x,*vs) for x,vs in c['rows']]),target=R.encode(c['target']),
            outputs=[R.encode(y) for y in c['ys']],method=method,anchors=[R.encode(x) for x in anchors],value=R.encode(value))
    def bind_verified(self,c,k,p,arity,new=False):
        m=self.m;b=self.book;ds=b.all_defs();xs,ys=c['xs'],c['ys'];w=arity-2;anchors=xs[:w]
        try:
            if any(CD.invoke(m,c['fn'],(x,),ds)!=y for x,y in zip(xs,ys)):raise Invalid('lift mismatch')
            if not self.fit(p,c['fn'],anchors,xs[w:],ys[w:],ds):return None
            value=CD.execute(m,p,(c['fn'],c['target'],*anchors),ds)
        except Invalid:return None
        # Complete provenance recorded before the first transformer using the
        # method is defined. Method dependencies may be earlier methods.
        if new and k not in b.methods:
            origin=self.evidence(c,k,anchors,value)
            origin.update(fit=D.fit_record(xs[w:-2],ys[w:-2]),confirmation=D.fit_record(xs[-2:],ys[-2:]),
                          scalar=c['scalar'],transformer_program=CD.transformer(c['scalar']))
            k=b.define_method(m,p,arity,origin)
        origin=self.evidence(c,k,anchors,value)
        t=c['known']
        if t is None:t=b.define(m,c['scalar'],len(c['ids']),origin)
        b.emit(m,dict(kind='transformer_binding',name=t,inherited=t in self.old,**origin))
        return dict(value=value,lane='collection',transformer=t,method=k,inherited=t in self.old,
            method_inherited=k in self.old_methods,indices=c['ids'],ports=c['ports'],
            target=origin['target'],anchors=origin['anchors'])
    def reuse(self,c):
        m=self.m;b=self.book;xs,ys=c['xs'],c['ys'];matched=False
        for k in b.method_names(m):
            ds=b.all_defs();d=ds[k];w=d['arity']-2
            if w<0 or w+4>len(xs):continue
            try:ok=self.fit(d['program'],c['obs'],xs[:w],xs[w:],ys[w:],ds)
            except Invalid:ok=False
            if ok:
                r=self.bind_verified(c,k,d['program'],d['arity'])
                if r is not None:matched=True;yield r
            yield None
        return matched
    def synth_width(self,c,w):
        m=self.m;b=self.book;xs,ys=c['xs'],c['ys'];anchors=xs[:w]
        # Repeated observations of the same output with distinct coordinates
        # cannot be inverted by a deterministic unary-target method.
        if len(set(ys[w:]))!=len(ys[w:]):return
        fitx=xs[w:-2];fity=ys[w:-2];ds=b.all_defs()
        seeds=[arg(1),inv(arg(0),arg(1))]
        for i in range(w):seeds.extend((arg(i+2),inv(arg(0),arg(i+2))))
        rows=tuple((c['obs'],y,*anchors) for y in fity)
        seen=set()
        for vv,p in MethodBank(m,rows,seeds,ds,fitx).stream():
            if p is None or vv!=fitx or p in seen:yield None;continue
            seen.add(p);arity=max(2,D.used_arity(p));a=arity-2
            try:
                if not self.fit(p,c['obs'],xs[:a],xs[a:],ys[a:],ds):yield None;continue
            except Invalid:yield None;continue
            k=D.program_name('collection_method',arity,p)
            r=self.bind_verified(c,k,p,arity,new=True)
            if r is not None:
                yield r
                # Continue only on root rejection, so synthesis can find an
                # alternative candidate without a fixed number of programs.
            yield None
    def lane(self,rows):
        m=self.m;b=self.book;rd=b.rd.defs;td=b.defs;n=len(rows)
        raw=tuple(vs for _,vs in rows);vectors=CD.equalized(raw);columns=tuple(zip(*vectors))
        memo=VectorMemo(m);seen=set();relation=[];features=[];feature_seen=set();extra=[]
        for i,v in enumerate(columns):
            m.pay('ac_feature',len(v))
            if v not in feature_seen:feature_seen.add(v);features.append((v,arg(i)))
            if i>=2 and v not in {columns[j] for j in extra}:extra.append(i)
        # Prefer observed varying features over constants. This is a
        # scheduling order only; every distinct observed feature is offered.
        features.sort(key=lambda z:len(set(z[0]))==1)
        extra.sort(key=lambda i:len(set(columns[i]))==1)
        jobs=[];serial=0;synth_seen=set()
        def add_synth(c):
            nonlocal serial
            if not self.synthesis:return
            sig=(c['target'],c['ys'])
            if sig in synth_seen:return
            synth_seen.add(sig)
            start=jobs[0][0] if jobs else 0
            # All sample-supported arities compete; no maximum anchor count.
            # Prefer two anchor examples on ties, as in CP67.
            for w in sorted(range(n-3),key=lambda w:(abs(w-2),w)):
                m.pay('ac_method_offer');heapq.heappush(jobs,(start,serial,self.synth_width(c,w)));serial+=1
        def offer(p,v,known=None,ids=None):
            m.pay('ac_projection_alias',len(v))
            if not CD.invariant(v,n) or v in seen:return
            seen.add(v);relation.append((v,p))
            c=self.context(td[known]['scalar'] if known else p,v,rows,known,ids)
            yield from self.reuse(c)
            # Reaching here means there was no certified root yet. Even a
            # successful fit can be wrong at the actual target.
            add_synth(c)
        def prior_one(k):
            d=td[k];w=d['ports']-2
            for binding in product(extra,repeat=w):
                m.pay('ac_binding_offer');ids=(0,1,*binding)
                # Repeated vector aliases need only one representative binding.
                if len(set(ids))!=len(ids):yield None;continue
                p=('project',k,*(arg(i) for i in ids))
                try:v=memo.eval(d['scalar'],tuple(columns[i] for i in ids),rd,td)
                except Invalid:yield None;continue
                yield from offer(p,v,k,ids);yield None
        def prior():
            # Each inherited transformer gets a paid fair rebinding frontier;
            # root-certified utility changes tie order, not exploration share.
            streams=[];known=set();uid=0
            while True:
                for k in sorted(set(td)-known,key=b.order):
                    m.pay('ac_prior_offer');known.add(k)
                    heapq.heappush(streams,(streams[0][0] if streams else 0,uid,prior_one(k)));uid+=1
                if not streams:return
                cost,i,s=heapq.heappop(streams);before=m.paid
                try:r=next(s)
                except (StopIteration,Invalid):yield None;continue
                heapq.heappush(streams,(cost+m.paid-before+1,i,s));yield r
        def relations():
            for k in b.rd.rank(m,'projection'):
                p=call(k,arg(0),arg(1))
                try:v=memo.eval(p,columns,rd,td)
                except Invalid:yield None;continue
                yield from offer(p,v);yield None
            for h in HEADS:
                for i,j in ((0,1),(1,0)):
                    p=app(h,arg(i),arg(j))
                    try:v=memo.op(h,columns[i],columns[j])
                    except Invalid:yield None;continue
                    yield from offer(p,v);yield None
            i=0
            while i<len(relation):
                a,p=relation[i]
                for z,q in features:
                    for h in HEADS:
                        for vv,ww,pp,qq in ((a,z,p,q),(z,a,q,p)):
                            m.pay('ac_relation_offer')
                            try:v=memo.op(h,vv,ww)
                            except Invalid:yield None;continue
                            yield from offer(app(h,pp,qq),v);yield None
                i+=1
        def general():
            for v,p in SharedBank(m,vectors,tuple(q for _,q in features),memo).stream():
                if p is not None:yield from offer(p,v)
                yield None
        def synth():
            cost,i,s=heapq.heappop(jobs);before=m.paid
            try:r=next(s)
            except (StopIteration,Invalid):return None
            heapq.heappush(jobs,(cost+m.paid-before+1,i,s));return r
        lanes={'relation':relations(),'prior':prior(),'general':general()};paid=Counter();turn=Counter()
        # Candidate generation and method acquisition share one portfolio.
        # Existing proof-producing methods justify an exploitation lead, but
        # novel methods always receive a growing paid share. When no method
        # exists, prioritize working the already-proposed method problems.
        known=bool(b.method_names(m))
        weights={'relation':2 if known else 1,'prior':2 if known else 1,'general':1,'synth':1 if known else 3}
        while lanes or jobs:
            choices=tuple(lanes)+(('synth',) if jobs else ())
            m.pay('ac_projection_dispatch',len(choices))
            # Newly available synthesis uses the current virtual frontier,
            # instead of accumulating free credit while absent.
            if jobs and not turn['synth']:paid['synth']=min((paid[q] for q in lanes),default=0)
            lane=min(choices,key=lambda x:(Fraction(paid[x],weights[x]),turn[x],x));before=m.paid
            try:r=synth() if lane=='synth' else next(lanes[lane])
            except (StopIteration,Invalid):
                if lane!='synth':del lanes[lane]
                yield None;continue
            actual=m.paid-before+1
            paid[lane]+=actual;turn[lane]+=1
            if lane=='synth' and not known:
                # Account for downstream work induced by offered projections.
                for q in lanes:paid[q]+=actual//2
            yield r

def run(mission,book,cap,record='task',synthesis=True,collection_only=False):
    m=U.Meter(cap);a=O.Arena(m);status='bounded';old=set(book.defs);rd=book.rd;legacy=rd.legacy
    old_rd=set(rd.defs);old_legacy=set(legacy.defs);old_methods={k for k,d in book.all_defs().items() if d['kind'] in ('method','collection_method')}
    old_local=set(book.methods);start=len(book.events);rs=len(rd.events);ls=len(legacy.events);partial=[0];fb=[0];rf=[0]
    tested=set();paid=Counter();slices=Counter();returns=Counter();prev=0;lanes={}
    try:
        q=B.mission_task(a,mission);g=B.freeze_params(a,q.args[0],a.value(q.args[1]));t=C.task(a,g)
        graph=U.Graph(a,m,g)
        if not collection_only:
            lanes=dict(relational=D.relation_lane(a,m,graph,rd,record,old_rd,rf),
                structure=U.local_route(a,m,graph,legacy,t,partial,old_legacy,record),forward=U.forward_route(a,m,graph,legacy))
        lanes['collection']=Search(a,m,graph,book,record,old,old_methods,synthesis).stream(fb)
        while lanes:
            m.pay('ac_dispatch',len(lanes))
            total=sum(book.lane_wins.values())
            def priority(x):
                credit=1+Fraction(book.lane_wins[x],1+total)
                return (Fraction(paid[x]+1,returns[x]+1)/credit,slices[x],x)
            lane=min(lanes,key=priority);before=m.paid
            try:c=next(lanes[lane])
            except (StopIteration,Invalid):del lanes[lane];continue
            slices[lane]+=1
            if lane=='structure':returns[lane]+=partial[0]-prev;prev=partial[0]
            if c is not None:
                v=c['value'];m.pay('ac_root_attempt')
                if v not in tested:
                    tested.add(v);started=m.paid
                    try:U.trial_body(a,m,t,v);p=U.witness_proof(a,m,t,v)
                    except Invalid:
                        p=None
                        if c['lane']=='collection':fb[0]+=1
                        if c['lane']=='relational':rf[0]+=1
                    if p is None and c['lane']=='collection':book.reject(m,c,m.paid-started)
                    if p is not None:
                        winner=dict(c,value=R.encode(v));root=a.pack(t);cert=a.pack(p)
                        cost=m.paid-started
                        book.emit(m,dict(kind='certified',problem=record,winner=winner,task=root,proof=cert,utility_cost=cost))
                        if c['lane']=='collection':book.account(c,True,cost)
                        book.lane_wins[lane]+=1;status='certified';break
            paid[lane]+=m.paid-before
        if status!='certified':status='exhausted'
    except U.Exhausted:status='bounded'
    except Invalid as ex:status='outside';reason=str(ex)
    r=dict(record=record,status=status,paid=m.paid,ledger=dict(sorted(m.count.items())),tested=len(tested),partial_edges=partial[0],
           new_transformers=len(set(book.defs)-old),new_methods=len(set(book.methods)-old_local),new_definitions=len(set(rd.defs)-old_rd),
           legacy_definitions=len(set(legacy.defs)-old_legacy),inherited_names=len(old),events=book.events[start:],rd_events=rd.events[rs:],legacy_events=legacy.events[ls:])
    if status=='certified':r.update(winner=winner,task=root,proof=cert)
    if status=='outside':r['reason']=reason
    return r
