"""V208 joint trace induction for typed B request/result continuations.

The source is an actual checked service receipt with ordered child receipts.
Only checked dataflow, not mathematical answers or a native host, is learned.
A name is a proposal; its actual consumer checks every request and return
against the incumbent contract. The direct route remains available.
"""
from . import base_objects as O, dependent_build as DB, scoped_proof as C
from . import induce_core as I
from .program_kernel import Invalid

MAX_NAMES=4
MAX_EXAMPLES=8
MAX_OFFERS=8
MAX_TRACE_NODES=512
ERRORS=(Invalid,I.CannotInduce)


# CP24 permits zero/one-dependency traces for explicitly typed new
# interfaces. Existing CP21 route/cost accounting is unchanged otherwise.
def typed_interface(a,d):
    pending=[d.args[0],d.args[3]];seen=set()
    while pending:
        a.pay('service_interface_visit');x=pending.pop()
        if x in seen:continue
        seen.add(x)
        if x.op in ('type/type','type/callable','type/relation','type/service-request','type/service-result','type/result-of','type/variant'):
            return True
        if x.kind=='tuple' or x.op in ('type/tuple','type/tagged'):pending.extend(x.args)
    return False


def trace_length(a,d,n):
    return 2<=n<=DB.MAX_STEPS or 0<=n<2 and typed_interface(a,d)


def source(a,m,r,memo):
    t,v,p=DB.checked(r,memo)
    anchor,d,args=O.need(t,'task/service',3)
    _,rows,out=O.need(p,'evidence/checked-construction',3)
    if rows.kind!='tuple' or not trace_length(a,d,len(rows.args)) or len(args.args)>=DB.MAX_STEPS:
        raise Invalid('service trace interface bound')
    # Avoid arbitrary-size inspection, even on existing checked objects.
    pending=[r];seen=set()
    while pending:
        a.pay('service_trace_node')
        x=pending.pop()
        if x in seen:continue
        seen.add(x)
        if len(seen)>MAX_TRACE_NODES:raise Invalid('service trace node cap')
        pending.extend(x.args)
    if DB.binding(a,m,t,p,memo) is not v:raise Invalid('service trace source binding')
    return t,rows.args,out


def signature(a,t,rows):
    # Self-call is a structural relation, not a guessed mathematical class.
    return a.seq(*(a.seq(a.symbol(r.args[0].op),a.atom(r.args[0].op=='task/service' and r.args[0].args[1] is t.args[1])) for r in rows))


def key(a,t,rows):
    return a.seq(t.args[1],signature(a,t,rows))


class Template(I.Infer):
    """Reuse V208 vector projection and joint dataflow inference.

    No source literals (including equal Boolean values) are copied. Only
    B constructors already admitted by the structural service interpreter
    survive translation. All other inferred object constructors are refused.
    """
    def __init__(self,a,episodes,memo):
        super().__init__(a,episodes,())
        self.memo=memo;self.refs={};self.prior=[]
        self.anchors=tuple(e[0].args[0] for e in episodes)
        self.inputs=[self.anchors]
        self.inputs.extend(tuple(e[0].args[2].args[i] for e in episodes) for i in range(len(episodes[0][0].args[2].args)))
        for i,vec in enumerate(self.inputs):self.bind(vec,a.call('build/input',a.atom(i)))

    def boolean(self,vec):return None

    def bind(self,vec,expr):
        self.refs[self.variable(vec)]=expr

    def translate(self,e):
        a=self.a
        if e.op=='logic/var':return self.refs[e]
        if e.op=='logic/project':
            x,path=e.args;r=self.translate(x)
            for i in path.args:
                if type(i.atom) is not int or not 0<=i.atom<DB.MAX_STEPS:raise Invalid('service projection bound')
                r=a.call('build/project',r,i)
            return r
        if e.op=='logic/tuple':
            return a.call('build/tuple',a.seq(*(self.translate(x) for x in e.args)))
        if e.op=='logic/app':
            tag,xs=e.args
            if tag.atom.startswith('object/'):
                return a.call('build/record',tag,a.seq(*(self.translate(x) for x in xs.args)))
            if tag.atom=='task/subtask' and len(xs.args)==1:
                return a.call('build/subtask',self.translate(xs.args[0]))
            if tag.atom=='task/service' and len(xs.args)==3:
                return a.call('build/invoke',*(self.translate(x) for x in xs.args))
            if tag.atom=='task/complete' and len(xs.args)==3:
                return a.call('build/complete',self.translate(xs.args[1]),self.translate(xs.args[2]))
            if tag.atom in ('task/completion-information','task/completion-representation','task/completion-population') and len(xs.args)==2:
                return a.call('build/'+tag.atom[5:],self.translate(xs.args[1]))
            if tag.atom=='task/synthesize' and len(xs.args)==4:
                return a.call('build/synthesize',*(self.translate(x) for x in xs.args))
        raise Invalid('unadmitted trace constructor or copied literal')

    def data(self,vec):
        return self.translate(self.resolve(tuple(vec)))

    def reg(self,i):return self.a.call('build/ref',self.a.atom(i))

    def request(self,vec):
        a=self.a
        # Exact checked-name and checked-return constructors require prior
        # receipts, even if their output would look like constructible data.
        for i,rs in enumerate(self.prior):
            a.pay('service_trace_name_match',len(vec))
            if all(q is a.call('task/name',a.call('claim',r.args[0],r.args[1])) for q,r in zip(vec,rs)):
                return a.call('build/name',self.reg(i))
        # A context extension is only permitted via the already checked
        # lift/name dependency contract, never guessed from a context shape.
        for k,rets in enumerate(self.inputs):
            if not all(x.op=='task/return' for x in rets):continue
            for i,rs in enumerate(self.prior):
                for j,ns in enumerate(self.prior):
                    a.pay('service_trace_return_match',len(vec))
                    if i==j:continue
                    try:
                        for ret,r,n,q in zip(rets,rs,ns,vec):
                            claim=a.call('claim',r.args[0],r.args[1])
                            if n.args[0] is not a.call('task/name',claim) or n.args[2] is not a.call('proof/task-dependency',r) or C.return_request(a,ret,r) is not q:
                                raise Invalid('different return receipt')
                    except Invalid:continue
                    return a.call('build/checked-return',a.call('build/input',a.atom(k)),self.reg(i),self.reg(j))
        try:return self.data(vec)
        except ERRORS:
            if all(q.op=='task/prove' and q.args[1] is anchor.args[1] for q,anchor in zip(vec,self.anchors)):
                return a.call('build/proof-request',self.data(tuple(q.args[0] for q in vec)),a.call('build/input',a.atom(0)))
            raise

    def body(self):
        a=self.a
        steps=[]
        for i in range(len(self.examples[0][1])):
            rs=tuple(e[1][i] for e in self.examples)
            steps.append(self.request(tuple(r.args[0] for r in rs)))
            self.prior.append(rs);self.bind(rs,self.reg(i))
        out=self.data(tuple(e[2] for e in self.examples))
        d=self.examples[0][0].args[1]
        types,_,_,ot=DB.definition_parts(a,d)
        return DB.service_definition(a,(a.call('type/proof-request'),*types.args),steps,out,ot)


def invocation(a,t,entry):
    old,d,sig,rows=O.need(entry,'definition/trace-service-origin',4)
    anchor,name,args=O.need(t,'task/service',3)
    if name is not old or args.kind!='tuple' or rows.kind!='tuple' or len(rows.args)!=2 or any(r.args[0].args[2] is args for r in rows.args):
        raise Invalid('service contract demand differs from origin')
    return DB.service_task(a,anchor,d,(anchor,*args.args))


def derive(a,m,r0,r1,memo):
    e0,e1=(source(a,m,r,memo) for r in (r0,r1));t0,t1=e0[0],e1[0]
    if t0.args[2] is t1.args[2] or key(a,t0,e0[1]) is not key(a,t1,e1[1]):
        raise Invalid('service sources are not distinct aligned traces')
    d=Template(a,(e0,e1),memo).body()
    # Rehearse actual complete request vectors and exact returned object.
    for t,rows,out in (e0,e1):
        q=DB.service_task(a,t.args[0],d,(t.args[0],*t.args[2].args))
        if DB.certificate(a,m,q,rows,memo).args[2] is not out:raise Invalid('service trace rehearsal differs')
    return a.call('definition/trace-service-origin',t0.args[1],d,signature(a,t0,e0[1]),a.seq(r0,r1))


def verify_result(a,m,t,entry,rows,memo):
    q=invocation(a,t,entry)
    inferred=DB.certificate(a,m,q,rows,memo)
    direct=DB.certificate(a,m,t,rows,memo)
    if inferred.args[2] is not direct.args[2]:raise Invalid('service inferred return differs')
    return direct


class Book:
    def __init__(self,a,m,cap):
        self.a,self.m=a,m;self.cap=min(MAX_NAMES,cap)
        self.examples={};self.entries={};self.offers=[];self.uses=[];self.refusals=[]

    def has_state(self):return bool(self.examples or self.entries or self.offers)

    def observe(self,r,memo):
        a,m=self.a,self.m
        if not self.cap or len(self.entries)>=self.cap:return None
        # Only live checked multi-request service records enter this library.
        t=r.args[0]
        if t.op!='task/service' or not trace_length(a,t.args[1],len(r.args[2].args[1].args)):return None
        try:
            t,rows,out=source(a,m,r,memo);k=key(a,t,rows)
            if k in self.entries:return None
            old=self.examples.get(k)
            if old is None:
                if len(self.examples)<MAX_EXAMPLES:self.examples[k]=r
                return None
            if old.args[0].args[2] is t.args[2]:return None
            entry=derive(a,m,old,r,memo)
        except ERRORS:return None
        self.entries[k]=entry
        return entry

    def offer(self,t,memo):
        a,m=self.a,self.m
        if not self.entries or len(self.offers)>=MAX_OFFERS or t.op!='task/service' or any(o.args[0] is t for o in self.offers):return None
        for entry in self.entries.values():
            if entry.args[0] is not t.args[1]:continue
            try:
                q=invocation(a,t,entry)
                # Cheap open applicability check: compare first actual
                # request and guard; later steps are independently checked.
                first=DB.next_request(a,m,t,(),memo)
                if DB.next_request(a,m,q,(),memo) is not first:continue
                if first is None:
                    # Zero-step output is a named constructor, checked against
                    # direct execution on this new demand before offering.
                    verify_result(a,m,t,entry,(),memo)
            except ERRORS:continue
            o=a.seq(t,entry);self.offers.append(o);return o
        return None

    def admit(self,t,o):
        if o.kind!='tuple' or len(o.args)!=2 or o.args[0] is not t or o not in self.offers or o.args[1] not in self.entries.values():
            raise Invalid('unadmitted service trace offer')
        if o in self.refusals or any(x.args[0] is o for x in self.uses):raise Invalid('completed service offer')
        return invocation(self.a,t,o.args[1])

    def next_request(self,t,o,rows,memo):
        a,m=self.a,self.m;q=self.admit(t,o)
        direct=DB.next_request(a,m,t,rows,memo)
        candidate=DB.next_request(a,m,q,rows,memo)
        if candidate is not direct:raise Invalid('service contract request differs')
        return candidate

    def refuse(self,o):
        if o not in self.offers or o in self.refusals or any(x.args[0] is o for x in self.uses):raise Invalid('foreign service refusal')
        self.refusals.append(o)

    def consume(self,o,r,memo):
        a,m=self.a,self.m;t,entry=o.args
        self.admit(t,o)
        if memo.get(t) is not r or verify_result(a,m,t,entry,r.args[2].args[1].args,memo) is not r.args[2]:
            raise Invalid('service consumption is not checked original result')
        self.uses.append(a.seq(o,r))

    def snapshot(self):
        a=self.a
        return a.call('library/service-traces',a.seq(*(a.seq(k,r) for k,r in self.examples.items())),
            a.seq(*(a.seq(k,e) for k,e in self.entries.items())),a.seq(*self.offers),a.seq(*self.uses),a.seq(*self.refusals))

    @classmethod
    def restore(cls,a,m,cap,wire,memo):
        b=cls(a,m,cap)
        if wire is None:return b
        ex,entries,offers,uses,refusals=O.need(wire,'library/service-traces',5)
        if any(x.kind!='tuple' for x in (ex,entries,offers,uses,refusals)) or not b.cap or len(ex.args)>MAX_EXAMPLES or len(entries.args)>b.cap or len(offers.args)>MAX_OFFERS:
            raise Invalid('service trace checkpoint bounds')
        for row in ex.args:
            if row.kind!='tuple' or len(row.args)!=2:raise Invalid('service example row')
            k,r=row.args;t,rs,_=source(a,m,r,memo)
            if k is not key(a,t,rs) or k in b.examples:raise Invalid('service example checkpoint key')
            b.examples[k]=r
        for row in entries.args:
            if row.kind!='tuple' or len(row.args)!=2:raise Invalid('service name row')
            k,e=row.args;_,_,_,rs=O.need(e,'definition/trace-service-origin',4)
            if rs.kind!='tuple' or len(rs.args)!=2 or k in b.entries or b.examples.get(k) is not rs.args[0]:
                raise Invalid('service trace checkpoint origin')
            try:reconstructed=derive(a,m,*rs.args,memo)
            except I.CannotInduce as exc:raise Invalid('uninducible service checkpoint origin') from exc
            if reconstructed is not e:raise Invalid('service trace checkpoint origin')
            t,rr,_=source(a,m,rs.args[0],memo)
            if key(a,t,rr) is not k:raise Invalid('service trace checkpoint key')
            b.entries[k]=e
        for o in offers.args:
            if o.kind!='tuple' or len(o.args)!=2 or o.args[1] not in b.entries.values() or any(x.args[0] is o.args[0] for x in b.offers):
                raise Invalid('service trace checkpoint offer')
            t,entry=o.args;q=invocation(a,t,entry)
            first=DB.next_request(a,m,t,(),memo)
            if DB.next_request(a,m,q,(),memo) is not first:raise Invalid('service checkpoint offer applicability')
            if first is None:verify_result(a,m,t,entry,(),memo)
            b.offers.append(o)
        for row in uses.args:
            if row.kind!='tuple' or len(row.args)!=2:raise Invalid('service use checkpoint row')
            b.consume(*row.args,memo)
        for o in refusals.args:b.refuse(o)
        return b
