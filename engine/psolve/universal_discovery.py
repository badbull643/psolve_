"""CP66 experimental goal-directed structural synthesis.

Only the existing elementary semantics and proof rules decide correctness.
There is no inverse table, coefficient extraction, domain scan or answer input.
A local goal on an incidence edge is solved by competing typed scalar programs;
checked programs are named and may be called/composed by later programs.
The graph projection policy and scheduler are supplied, not self-discovered.
"""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
import hashlib
import json

from . import base_objects as O, base_engine as B, reasoning as R, mission as M, terms as T
from . import elementary as E, proof_rules as Q, scoped_proof as C
from .program_kernel import Invalid

class Exhausted(Exception):
    pass

class Meter:
    def __init__(self, cap):
        self.cap, self.paid, self.count = cap, 0, Counter()
    def pay(self, kind, n=1):
        if type(n) is not int or n < 0: raise Invalid('invalid resource quote')
        if self.paid + n > self.cap:
            self.count['unspent_to_cap'] += self.cap-self.paid
            self.paid = self.cap
            raise Exhausted
        self.paid += n; self.count[kind] += n

def canon(x):
    return json.dumps(x, sort_keys=True, separators=(',',':')).encode()

def scalar(x):
    return R.encode(x)

def quote_number(m,x):
    # Charge size as well as the primitive operation, including rational data.
    if type(x) is bool: m.pay('ud_scalar_bits'); return
    if type(x) not in (int,Fraction): raise Invalid('non-scalar')
    p,q=(x.numerator,x.denominator) if type(x) is Fraction else (x,1)
    m.pay('ud_scalar_bits',1+(p.bit_length()+q.bit_length())//64)

def step(m,op,values):
    for x in values: quote_number(m,x)
    y=E.step(op,tuple(values),m); quote_number(m,y); return y

def scalar_eval(a,m,n):
    m.pay('ud_eval_term')
    if n.op=='term/const':
        x=Q.literal(a,n); quote_number(m,x); return x
    return step(m,n.op[5:],tuple(scalar_eval(a,m,c) for c in n.args))

def ground_proof(a,m,t):
    """Local proof producer, constructing existing explicit proof objects.
    Iterative reductions: never assert an evaluated proposition without replay.
    """
    g,c=C.goal_context(a,t)
    if c is not C.empty(a): raise Invalid('scope')
    cur=t; frames=[]
    while True:
        m.pay('ud_proof_goal')
        g=cur.args[0]
        if g is Q.const(a,True):
            p=C.proof(a,cur,'truth',(),()); break
        if g.op=='term/member':
            try: needs=C.checked_premises(a,m,cur,'integer-member',())
            except Invalid: pass
            else:
                cs=tuple(ground_proof(a,m,n) for n in needs)
                p=C.proof(a,cur,'integer-member',(),cs); break
        site=None
        for path,n in Q.sites(g):
            m.pay('ud_proof_site')
            if n.op[5:] in E.SIGNATURES and all(x.op=='term/const' for x in n.args):
                site=path; break
        if site is None: raise Invalid('no closed proof return')
        pl,sub=Q.local_prepare(a,m,g,a.symbol('elementary-replace'),a.datum(site)).args
        if len(sub.args)!=1: raise Invalid('nonlocal reduction')
        frames.append((cur,pl.args)); cur=C.task(a,sub.args[0],c)
    for old,payload in reversed(frames):
        p=C.proof(a,old,'elementary-replace',payload,(p,))
    return p

def trial_body(a,m,t,value):
    # A candidate-only check using the same approved elementary operations.
    # Final certification still constructs and replays the root proof.
    w=Q.const(a,value)
    member,body=C.checked_premises(a,m,t,'exists-intro',(w,))
    for n in C.checked_premises(a,m,member,'integer-member',()):
        if scalar_eval(a,m,n.args[0]) is not True:raise Invalid('membership candidate')
    if scalar_eval(a,m,body.args[0]) is not True:raise Invalid('body candidate')

def witness_proof(a,m,t,value):
    w=Q.const(a,value)
    ns=C.checked_premises(a,m,t,'exists-intro',(w,))
    cs=tuple(ground_proof(a,m,n) for n in ns)
    p=C.proof(a,t,'exists-intro',(w,),cs)
    C.replay(a,m,t,p); return p

def local_proof(a,m,shape,params,value):
    """One explicit proved relation, target is an input, never a secret."""
    head,holes=shape; target,*closed=params
    j=iter(closed); xs=tuple(value if i in holes else next(j) for i in range(len(holes)+len(closed)))
    expr=a.call('term/'+head,*(Q.const(a,x) for x in xs))
    t=C.task(a,a.call('term/eq',expr,Q.const(a,target)))
    p=ground_proof(a,m,t); C.replay(a,m,t,p)
    return a.pack(t),a.pack(p)

def reconstruct(m,shape,closed,x):
    head,holes=shape; j=iter(closed)
    return step(m,head,tuple(x if i in holes else next(j) for i in range(len(holes)+len(closed))))

@dataclass(frozen=True)
class Closure:
    arity: int
    body: tuple

def arg(i): return ('arg',i)
def app(op,*xs): return ('apply',op,*xs)
def call(name,*xs): return ('invoke',('named',name),*xs)

def tupleize(x):
    return tuple(tupleize(v) for v in x) if isinstance(x,(tuple,list)) else x

def run_program(m,p,inputs,defs,stack=()):
    """Structural program interpreter, including program-valued arguments.
    No native eval, arbitrary host calls or syntax-to-answer oracle.
    Named calls can only reference content-addressed earlier definitions.
    """
    m.pay('ud_instruction')
    op,*xs=p
    if op=='arg':
        if len(xs)!=1 or type(xs[0]) is not int or not 0<=xs[0]<len(inputs): raise Invalid('argument')
        return inputs[xs[0]]
    if op=='named':
        if len(xs)!=1 or xs[0] not in defs or xs[0] in stack: raise Invalid('unbound/cyclic program')
        d=defs[xs[0]]; return Closure(d['arity'],d['program'])
    if op=='lambda':
        arity,body=xs
        if type(arity) is not int or arity<0: raise Invalid('lambda arity')
        return Closure(arity,body)
    if op=='apply':
        head,*args=xs
        return step(m,head,tuple(run_program(m,q,inputs,defs,stack) for q in args))
    if op=='invoke':
        f,*args=xs; fn=run_program(m,f,inputs,defs,stack)
        if not isinstance(fn,Closure) or len(args)!=fn.arity: raise Invalid('call type')
        vals=tuple(run_program(m,q,inputs,defs,stack) for q in args)
        names=(*stack,f[1]) if f[0]=='named' else stack
        return run_program(m,fn.body,vals,defs,names)
    if op=='compose':
        # A program can take a program and return a program: create a
        # composition of two unary functions as executable AST data.
        f,g=(run_program(m,q,inputs,defs,stack) for q in xs)
        if not isinstance(f,Closure) or not isinstance(g,Closure) or f.arity!=1 or g.arity!=1:
            raise Invalid('composition type')
        return Closure(1,('invoke',('lambda',1,f.body),('invoke',('lambda',1,g.body),arg(0))))
    raise Invalid('unknown structural instruction')

def dependencies(p):
    if p[0]=='named': return (p[1],)
    return tuple(n for q in p[1:] if isinstance(q,tuple) for n in dependencies(q))

class Book:
    def __init__(self):
        self.defs={}; self.observations=Counter(); self.events=[]; self.new=[]
    def emit(self,m,event):
        # Meter deterministic serialization size, no time-dependent policy.
        m.pay('ud_log',1+len(canon(event))//64)
        self.events.append(event)
    def define(self,m,shape,arity,p,origin):
        key=hashlib.sha256(canon((shape,arity,p))).hexdigest()
        m.pay('ud_name',1+len(canon(p))//32)
        if key not in self.defs:
            got=run_program(m,p,tuple(R.decode(x) for x in origin['params']),self.defs)
            if not step(m,'eq',(got,R.decode(origin['value']))):raise Invalid('definition/source mismatch')
            ds=tuple(dict.fromkeys(dependencies(p)))
            if any(n not in self.defs for n in ds): raise Invalid('foreign definition dependency')
            d=dict(shape=shape,arity=arity,program=p,dependencies=ds,origin=origin)
            self.emit(m,dict(kind='defined',name=key,definition=d))
            self.defs[key]=d; self.new.append(key)
        return key
    def rank(self,m,shape,arity=None):
        rows=[]
        for k,d in self.defs.items():
            m.pay('ud_library_scan')
            if (arity is not None and d['arity']!=arity) or d['shape']!=shape: continue
            wins=self.observations[k,'win']; loss=self.observations[k,'loss']
            cost=self.observations[k,'cost']
            rows.append((Fraction(cost+1,wins+1),loss,-wins,k))
        m.pay('ud_rank',len(rows))
        return tuple(r[-1] for r in sorted(rows))
    def observe(self,m,k,win,cost):
        m.pay('ud_observe')
        self.emit(m,dict(kind='call_observation',name=k,checked=win,paid=cost))
        self.observations[k,'win' if win else 'loss']+=1; self.observations[k,'cost']+=cost
    def snapshot(self):
        return dict(definitions=self.defs,observations=[[k,t,v] for (k,t),v in sorted(self.observations.items())])

class Graph:
    """Occurrence-indexed constructor and identity hyperedges of B syntax.
    All vertices/edges are derived; no fixed number of views/ports.
    """
    def __init__(self,a,m,g):
        self.a,self.m=a,m
        self.focus,domain,body=O.need(g,'term/exists',3)
        self.body=body;self.vertices={};self.children={};self.identities={};self.open={};self.values={}
        def visit(n,path):
            m.pay('ud_vertex'); self.vertices[path]=n;self.identities.setdefault(n,[]).append(path)
            if n is self.focus:
                self.open[path]=True; self.children[path]=(); return True
            if n.op=='term/const':
                self.children[path]=(); self.open[path]=False
                try:
                    v=Q.literal(a,n)
                    if E.sort(v)=='N': self.values[path]=v
                except Invalid: pass
                return False
            if n.op is None or n.op[5:] not in E.SIGNATURES: raise Invalid('outside elementary graph')
            children=tuple((*path,i) for i in range(len(n.args))); self.children[path]=children
            m.pay('ud_incidence',len(children))
            flags=[visit(c,p) for p,c in zip(children,n.args)]
            self.open[path]=any(flags)
            if not self.open[path]:
                try:
                    v=scalar_eval(a,m,n)
                    if E.sort(v)=='N':self.values[path]=v
                except Invalid: pass
            return self.open[path]
        visit(body,())
        for paths in self.identities.values():m.pay('ud_identity_incidence',len(paths))
    def ports(self):
        # Every closed numeric occurrence plus actual incidence cardinalities.
        # Counts are generic graph metadata, not extracted coefficients.
        out=[(p,v) for p,v in self.values.items()]
        for paths in self.identities.values():
            self.m.pay('ud_port_count')
            out.append((('identity',paths[0]),len(paths)))
        for p,cs in self.children.items():
            self.m.pay('ud_port_arity')
            if cs:out.append((('arity',p),len(cs)))
        return out
    def obligation(self):
        # Goal adapter is explicitly declared: observable equality has one
        # closed side and a dependency on the existential focus in the other.
        if self.body.op!='term/eq':raise Invalid('no equality target')
        a,b=self.children[()]
        if self.open[a] == self.open[b]:raise Invalid('no single closed target')
        here,other=(a,b) if self.open[a] else (b,a)
        if other not in self.values: raise Invalid('no scalar target')
        target=self.values[other]; spine=[]
        while self.vertices[here] is not self.focus:
            self.m.pay('ud_dependency_walk')
            cs=self.children[here]; holes=tuple(i for i,p in enumerate(cs) if self.open[p])
            if not holes or len({self.vertices[cs[i]] for i in holes})!=1:break
            closed=tuple(p for i,p in enumerate(cs) if i not in holes)
            head=self.vertices[here].op[5:]
            if E.SIGNATURES.get(head)!=('NN','N') or any(p not in self.values for p in closed):break
            spine.append(((head,holes),tuple(self.values[p] for p in closed),here))
            here=cs[holes[0]]
        return target,tuple(spine),here

def frontier_tuples(i,n):
    # Disjoint partitions by first position carrying the newest index.
    for pos in range(n):
        for pre in product(range(i),repeat=pos):
            for post in product(range(i+1),repeat=n-pos-1):
                yield (*pre,i,*post)

class Synthesis:
    """Lazy value-frontier closure under all typed primitives and named calls.
    A single actual resource budget bounds growth, not a plan/depth/arity cap.
    Value aliases collapse only inside this concrete obligation.
    """
    def __init__(self,m,book,inputs, use_calls=True):
        self.m,self.book,self.inputs=m,book,tuple(inputs)
        self.reg=[];self.seen=set();self.use_calls=use_calls
    def admit(self,v,p):
        self.m.pay('ud_alias')
        if E.sort(v)!='N' or v in self.seen:return False
        self.seen.add(v);self.reg.append((v,p));return True
    def candidates(self):
        m=self.m; defs=self.book.defs
        for i,v in enumerate(self.inputs):
            p=arg(i)
            if self.admit(v,p):yield v,p
        i=0
        while i<len(self.reg):
            # Each tuple is visited on the frontier containing its newest
            # operand. All operation orientations and operand reuse compete.
            ops=[('apply',h,len(sig[0])) for h,sig in E.SIGNATURES.items() if sig[1]=='N' and set(sig[0])=={'N'}]
            if self.use_calls:
                for k,d in tuple(defs.items()):
                    m.pay('ud_callable_scan')
                    # Only local functions in generic enumeration; macro
                    # calls compete directly with matching graph contexts.
                    if len(d['shape'])==1:ops.append(('call',k,d['arity']))
            streams=[]
            for mode,h,n in ops:
                m.pay('ud_generator')
                streams.append((mode,h,frontier_tuples(i,n)))
            while streams:
                nxt=[]
                for mode,h,it in streams:
                    m.pay('ud_enumeration')
                    try: is_=next(it)
                    except StopIteration:continue
                    nxt.append((mode,h,it))
                    if not is_ or max(is_)!=i:continue
                    ps=tuple(self.reg[j][1] for j in is_)
                    p=app(h,*ps) if mode=='apply' else call(h,*ps)
                    vs=tuple(self.reg[j][0] for j in is_)
                    try:
                        v=step(m,h,vs) if mode=='apply' else run_program(m,defs[h]['program'],vs,defs,(h,))
                    except Invalid:yield None,None;continue
                    if self.admit(v,p):yield v,p
                    else:yield None,None
                streams=nxt
            i+=1

def validate_segment(a,m,steps,target,value):
    """Check each relation of a proposed multi-edge transformation, from
    inner return to outer target. Returns independently replayable proofs.
    """
    cur=value; checked=[]
    for shape,closed,path in reversed(steps):
        out=reconstruct(m,shape,closed,cur)
        t,p=local_proof(a,m,shape,(out,*closed),cur)
        checked.append(dict(path=path,task=t,proof=p,params=[scalar(z) for z in (out,*closed)],value=scalar(cur)))
        cur=out
    if not step(m,'eq',(cur,target)):raise Invalid('segment target mismatch')
    return tuple(reversed(checked))

def program_value(m,book,k,vals):
    return run_program(m,book.defs[k]['program'],tuple(vals),book.defs,(k,))

def local_route(a,m,graph,book,t,progress,old_names,record):
    target,spine,stop=graph.obligation(); original=target; i=0; parts=[]; proof_rows=[]
    params=[target]
    # A program is assembled with formal target and positional closed ports,
    # not concrete source values. Entire checked compositions can be named.
    p=arg(0); arity=1
    while i<len(spine):
        picked=None
        # Existing named compositions match any contiguous graph segment.
        # Prefer observed price; longer segments compete without a width cap.
        matches=[]
        for end in range(i+1,len(spine)+1):
            key=tuple(s[0] for s in spine[i:end])
            for k in book.rank(m,key):
                wins=book.observations[k,'win'];loss=book.observations[k,'loss']
                matches.append((-len(key),Fraction(loss+1,wins+1),k,end))
        m.pay('ud_macro_rank',len(matches))
        for _,_,k,end in sorted(matches):
            before=m.paid; segment=spine[i:end]; actual=(target,*(v for _,vs,_ in segment for v in vs))
            try:
                z=program_value(m,book,k,actual)
                rows=validate_segment(a,m,segment,target,z)
            except Invalid:
                book.observe(m,k,False,m.paid-before);yield None;continue
            book.observe(m,k,True,m.paid-before)
            picked=(k,end,z,rows,actual[1:]);break
        if picked is None:
            shape,closed,path=spine[i]; actual=(target,*closed)
            trials=0
            for z,code in Synthesis(m,book,actual).candidates():
                if code is None:yield None;continue
                trials+=1;m.pay('ud_local_trial')
                try:
                    if not step(m,'eq',(reconstruct(m,shape,closed,z),target)):
                        yield None;continue
                    rows=validate_segment(a,m,spine[i:i+1],target,z)
                except Invalid:yield None;continue
                k=book.define(m,(shape,),len(actual),code,
                    dict(kind='edge',problem=record,path=path,trials=trials,params=[scalar(v) for v in actual],value=scalar(z),checks=rows))
                picked=(k,i+1,z,rows,closed);break
        if picked is None:return
        k,end,z,rows,closed=picked
        book.emit(m,dict(kind='checked_segment',problem=record,start=i,end=end,program=k,
                         inherited=k in old_names,checks=rows))
        progress[0]+=end-i; proof_rows.extend(rows); parts.append(k)
        p=call(k,p,*(arg(j) for j in range(arity,arity+len(closed))))
        arity+=len(closed);params.extend(closed);target=z;i=end
        # Acquire partial compositions too, independent of eventual root win.
        if i>1 and len(parts)>1:
            whole=tuple(s[0] for s in spine[:i])
            book.define(m,whole,arity,p,dict(kind='composition',problem=record,components=tuple(parts),
                params=[scalar(v) for v in params],value=scalar(target),checks=tuple(proof_rows)))
        yield None
    if graph.vertices[stop] is graph.focus:
        yield dict(value=target,lane='structure',program=p,components=parts,
                   ports=[scalar(v) for v in params])
    # At a branching open subgraph, synthesize a witness using the actual
    # residual proof target as an extra scalar input. No guessed inverse.
    else:
        ports=[target,*[v for _,v in graph.ports()]]
        for v,code in Synthesis(m,book,ports).candidates():
            if code is None:yield None;continue
            try:
                n=graph.vertices[stop]; w=Q.const(a,v)
                nt=a.term(T.substitute(a.to_term(n),graph.focus.args[0].atom,a.to_term(w)))
                if not step(m,'eq',(scalar_eval(a,m,nt),target)):yield None;continue
            except Invalid:yield None;continue
            yield dict(value=v,lane='residual',program=code,components=parts,ports=[scalar(z) for z in ports])

def forward_route(a,m,graph,book):
    ports=graph.ports()
    for v,p in Synthesis(m,book,[x for _,x in ports]).candidates():
        if p is None:yield None;continue
        yield dict(value=v,lane='forward',program=p,components=[],ports=[scalar(x) for _,x in ports])

def run(mission,book,cap,record='task'):
    m=Meter(cap);a=O.Arena(m);p=None;winner=None;status='bounded';old=set(book.defs)
    progress=[0];start_events=len(book.events); tested=set();lanes={}
    try:
        q=B.mission_task(a,mission);g=B.freeze_params(a,q.args[0],a.value(q.args[1]));t=C.task(a,g)
        graph=Graph(a,m,g)
        lanes={'structure':local_route(a,m,graph,book,t,progress,old,record),
               'forward':forward_route(a,m,graph,book)}
        paid=Counter();returns=Counter();slices=Counter();seen_progress=0
        while lanes:
            m.pay('ud_dispatch',len(lanes))
            lane=min(lanes,key=lambda x:(Fraction(paid[x]+1,returns[x]+1),slices[x],x))
            before=m.paid
            try: candidate=next(lanes[lane])
            except (StopIteration,Invalid):
                del lanes[lane];continue
            slices[lane]+=1
            if lane=='structure':
                returns[lane]+=progress[0]-seen_progress;seen_progress=progress[0]
            if candidate is not None:
                v=candidate['value'];m.pay('ud_root_attempt')
                if v not in tested:
                    tested.add(v)
                    try:
                        trial_body(a,m,t,v);p=witness_proof(a,m,t,v)
                    except Invalid:p=None
                    if p is not None:
                        winner=dict(candidate,value=scalar(v))
                        # Export and charge before marking the candidate accepted.
                        cert=a.pack(p);root=a.pack(t)
                        book.emit(m,dict(kind='certified',problem=record,winner=winner,task=root,proof=cert))
                        status='certified';break
            paid[lane]+=m.paid-before
        if status!='certified':status='exhausted'
    except Exhausted:status='bounded'
    except Invalid as exc:status='outside';reason=str(exc)
    result=dict(record=record,status=status,paid=m.paid,ledger=dict(sorted(m.count.items())),
                partial_edges=progress[0],tested=len(tested),new_definitions=len(set(book.defs)-old),
                inherited_names=len(old),events=book.events[start_events:])
    if status=='certified':result.update(winner=winner,task=root,proof=cert)
    if status=='outside':result['reason']=reason
    return result
