"""Generic concrete-trace to executable B capability induction.
No teacher rule AST, label, head, variable, template or problem input is read.
Align event signatures; generalize joint vectors of values; infer dataflow
from earlier inputs/outputs (including generic structural projections).
Reject any unresolved source-specific literal except Boolean conditions.
"""
import collections,hashlib,json
from . import base_objects as O,base_engine as B,learned_dispatch as V,residual_unified as U
class CannotInduce(Exception):pass

def walk(x):
    yield x
    for c in x.args:yield from walk(c)
def shape(e):
    t,steps,w=e
    return (t.op,len(t.args),w.args[1].op,tuple((g.op,g.args[0].atom,len(g.args[1].args)) if g.op=='trace/host' else (g.op,) if g.op=='trace/request-all' else (g.op,g.args[0].op,len(g.args[0].args)) for g in steps.args))
def apply_paths(v,path):
    for j in path:
        if j>=len(v.args):return None
        v=v.args[j]
    return v
class Infer:
    def __init__(self,a,examples,controls=()):
        self.a=a;self.examples=examples;self.bindings=[];self.n=0;self.controls=tuple(controls)
    def variable(self,vec,name=None):
        a=self.a
        if name is None:name='v'+str(self.n);self.n+=1
        x=a.call('logic/var',a.symbol(name));self.bindings.append((tuple(vec),x));return x
    def app(self,op,*args):return self.a.call('logic/app',self.a.symbol(op),self.a.seq(*args))
    def boolean(self,vec):
        first=vec[0];return first if first.kind=='atom' and type(first.atom)is bool and all(x is first for x in vec) else None
    def bind_output(self,vec):
        z=self.boolean(vec)
        return self.a.call('logic/literal',z) if z is not None else self.variable(vec)
    def resolve(self,vec):
        a=self.a;vec=tuple(vec);a.pay('induce_resolve',len(vec))
        for old,x in self.bindings:
            if old==vec:return x
        z=self.boolean(vec)
        if z is not None:return a.call('logic/literal',z)
        if all(x is vec[0] for x in vec) and vec[0] in self.controls:
            return a.call('logic/literal',vec[0])
        # Infer a projection only if the same structural path reproduces
        # that concrete vector in every distinct source observation.
        for root,ref in self.bindings:
            q=collections.deque([(root[0],())]);seen=set()
            while q:
                first,path=q.popleft();a.pay('induce_projection_visit')
                if path and first is vec[0] and all(apply_paths(x,path) is y for x,y in zip(root,vec)):
                    return a.call('logic/project',ref,a.seq(*(a.atom(i) for i in path)))
                if len(path)>=4 or first in seen:continue
                seen.add(first)
                for i,x in enumerate(first.args):q.append((x,path+(i,)))
        first=vec[0]
        if first.kind=='tuple' and all(x.kind=='tuple' and len(x.args)==len(first.args) for x in vec):
            return a.call('logic/tuple',*(self.resolve(tuple(x.args[j] for x in vec)) for j in range(len(first.args))))
        if first.op is not None and all(x.op==first.op and len(x.args)==len(first.args) for x in vec):
            return self.app(first.op,*(self.resolve(tuple(x.args[j] for x in vec)) for j in range(len(first.args))))
        raise CannotInduce('unexplained data, no source constants copied')
    def rule(self):
        a=self.a;ts=tuple(e[0] for e in self.examples)
        self.variable(ts,'task')
        # V197 rigid constructor shape + V204 structural variable matching:
        # preserve a common syntactic constructor spine, abstract its actual
        # data leaves. This is not a semantic or answer-conditioned guard.
        def spine(vec):
            z=vec[0]
            if z.op is not None and all(q.op==z.op and len(q.args)==len(z.args) for q in vec):
                return self.app(z.op,*(spine(tuple(q.args[i] for q in vec)) for i in range(len(z.args))))
            for prior,key in self.bindings:
                if prior==tuple(vec):return key
            return self.variable(vec)
        head=spine(ts)
        goals=[]
        for ix in range(len(self.examples[0][1].args)):
            gs=tuple(e[1].args[ix] for e in self.examples);g=gs[0]
            if g.op=='trace/host':
                inputs=[self.resolve(tuple(z.args[1].args[j] for z in gs)) for j in range(len(g.args[1].args))]
                out=self.bind_output(tuple(z.args[2] for z in gs))
                goals.append(a.call('goal/host',g.args[0],a.seq(*inputs),out))
            else:
                task=self.resolve(tuple(z.args[0] for z in gs));value=self.bind_output(tuple(z.args[1] for z in gs));proof=self.variable(tuple(z.args[2] for z in gs))
                goals.append(a.call('goal/request-all' if g.op=='trace/request-all' else 'goal/request',task,value,proof))
        result=self.resolve(tuple(e[2] for e in self.examples))
        body=a.call('inferred/body',head,a.seq(*goals),result)
        digest=hashlib.sha256(json.dumps(a.pack(body),sort_keys=True,separators=(',',':')).encode()).hexdigest()[:20]
        return a.call('definition/capability',a.symbol('acquired-'+digest),head,a.seq(*goals),result)

def rehearse(a,r,e):
    t,steps,w=e;_,head,goals,result=r.args
    env=V.match(a,head,t,V.match(a,V.expr(a,'$task'),t,a.call('logic/empty')))
    assert len(goals.args)==len(steps.args)
    for g,event in zip(goals.args,steps.args):
        if g.op=='goal/host':
            op,args,out=g.args;assert event.op=='trace/host' and event.args[0] is op
            assert tuple(V.evaluate(a,x,env) for x in args.args)==event.args[1].args
            env=V.match(a,out,event.args[2],env)
        else:
            task,v,p=g.args;assert event.op==('trace/request-all' if g.op=='goal/request-all' else 'trace/request')
            assert V.evaluate(a,task,env) is event.args[0]
            env=V.match(a,p,event.args[2],V.match(a,v,event.args[1],env))
    assert V.evaluate(a,result,env) is w

