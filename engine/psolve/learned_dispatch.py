"""V204 goal-directed B capability interpreter.

Rule heads, premises, proof templates, bindings and residual continuations
are B objects. Native iterators/hash maps are implementation indexes; the
interpreter has no mathematical task-kind switch or method-name reflection.
All outputs are proposals, never checker authority.
"""
from . import base_engine as B,base_objects as O,residual_unified as U
Invalid=B.Invalid
class Unbound(Exception):pass
class Mismatch(Exception):pass

def expr(a,wire):
    if isinstance(wire,str) and wire.startswith('$'):
        if len(wire)<2:raise Invalid('empty variable')
        return a.call('logic/var',a.symbol(wire[1:]))
    if isinstance(wire,list):
        if not wire or type(wire[0]) is not str:raise Invalid('expression shape')
        return a.call('logic/app',a.symbol(wire[0]),a.seq(*(expr(a,x) for x in wire[1:])))
    return a.call('logic/literal',a.datum(wire))

def lookup(env,symbol):
    while env.op=='logic/bind':
        prev,k,v=env.args
        if k is symbol:return v
        env=prev
    raise Unbound(symbol.atom)

def match(a,pattern,value,env):
    a.pay('dispatch_unify')
    if pattern.op=='logic/var':
        k,=pattern.args
        try:
            if lookup(env,k) is not value:raise Mismatch()
            return env
        except Unbound:return a.call('logic/bind',env,k,value)
    if pattern.op=='logic/literal':
        if pattern.args[0] is not value:raise Mismatch()
        return env
    if pattern.op!='logic/app':raise Invalid('pattern operation')
    symbol,children=pattern.args
    if value.op!=symbol.atom or len(value.args)!=len(children.args):raise Mismatch()
    for p,v in zip(children.args,value.args):env=match(a,p,v,env)
    return env

def bound(pattern,env):
    if pattern.op=='logic/var':
        try:lookup(env,pattern.args[0]);return True
        except Unbound:return False
    if pattern.op=='logic/literal':return True
    if pattern.op=='logic/app':return all(bound(x,env) for x in pattern.args[1].args)
    if pattern.op=='logic/project':return bound(pattern.args[0],env)
    if pattern.op=='logic/tuple':return all(bound(x,env) for x in pattern.args)
    raise Invalid('expression operation')

def evaluate(a,p,env):
    a.pay('dispatch_expression')
    if p.op=='logic/var':return lookup(env,p.args[0])
    if p.op=='logic/literal':return p.args[0]
    if p.op=='logic/app':return a.call(p.args[0].atom,*(evaluate(a,x,env) for x in p.args[1].args))
    if p.op=='logic/tuple':return a.seq(*(evaluate(a,x,env) for x in p.args))
    if p.op=='logic/project':
        x=evaluate(a,p.args[0],env)
        for j in p.args[1].args:
            a.pay('dispatch_projection');i=j.atom
            if type(i) is not int or not 0<=i<len(x.args):raise Invalid('projection path')
            x=x.args[i]
        return x
    raise Invalid('expression operation')

def compatible(a,p,v):
    a.pay('dispatch_shape_guard')
    if p.op=='logic/var':return True
    if p.op=='logic/literal':return p.args[0] is v
    if p.op!='logic/app':raise Invalid('pattern operation')
    symbol,children=p.args
    return v.op==symbol.atom and len(v.args)==len(children.args) and all(compatible(a,x,y) for x,y in zip(children.args,v.args))

class Dispatch:
    """V210/V204 checked in-memory capability index, dependency continuations.

    No wire catalogue loader or injected callback registry. Only the explicit
    local proof-inference constructor is executable as a host operation.
    A continuation yields one request at a time; the common agenda owns the
    child proof, cycle guard, meter and checkpoint.
    """
    def __init__(self,a,m):
        self.a,self.m=a,m
        self.index={};self.names=set()
        self.empty=a.call('logic/empty')
        self.taskvar=expr(a,'$task')
    def admit(self,r):
        name,head,goals,result=O.need(r,'definition/capability',4)
        if name.kind!='symbol' or name in self.names or goals.kind!='tuple':raise Invalid('foreign capability')
        for g in goals.args:
            if g.op=='goal/host':
                op,args,pattern=O.need(g,'goal/host',3)
                if op.atom!='proof-local-prepare' or args.kind!='tuple' or len(args.args)!=3:raise Invalid('undeclared host primitive')
            elif g.op not in ('goal/request','goal/request-all') or len(g.args)!=3:raise Invalid('premise shape')
        key=head.args[0].atom if head.op=='logic/app' else None
        self.index.setdefault(key,[]).append(r);self.names.add(name)
    def candidates(self,t):
        # A rigid structural discriminator before authoritative V204 binding.
        # No values, arithmetic, domain property or oracle is inspected.
        a=self.a
        rows=tuple(self.index.get(t.op,()))+tuple(self.index.get(None,()))
        return tuple(r for r in rows if compatible(a,r.args[1],t))
    def start(self,t,r):
        a=self.a;a.pay('dispatch_capability_match')
        name,head,goals,result=r.args
        try:env=match(a,head,t,match(a,self.taskvar,t,self.empty))
        except Mismatch:return None
        return a.call('search/continuation',t,r,goals,env)
    def ready(self,g,env):
        if g.op=='goal/host':return all(bound(x,env) for x in g.args[1].args)
        if g.op in ('goal/request','goal/request-all'):return bound(g.args[0],env)
        raise Invalid('premise operation')
    def advance(self,state):
        from . import proof_rules as Q
        a=self.a;a.pay('dispatch_continuation')
        t,r,goals,env=O.need(state,'search/continuation',4)
        if not goals.args:
            try:return 'done',evaluate(a,r.args[3],env)
            except Unbound as ex:raise Invalid('unbound proof template') from ex
        index=next((i for i,g in enumerate(goals.args) if self.ready(g,env)),None)
        if index is None:raise Invalid('deadlocked capability')
        g=goals.args[index];remain=a.seq(*(goals.args[:index]+goals.args[index+1:]))
        nextstate=a.call('search/continuation',t,r,remain,env)
        if g.op=='goal/host':
            op,args,pattern=g.args
            if op.atom!='proof-local-prepare':raise Invalid('undeclared host primitive')
            a.pay('dispatch_host')
            values=tuple(evaluate(a,x,env) for x in args.args)
            value=Q.local_prepare(a,self.m,*values)
            new=match(a,pattern,value,env)
            return 'continue',a.call('search/continuation',t,r,remain,new)
        arg,pv,pw=g.args
        child=evaluate(a,arg,env)
        if g.op=='goal/request':
            return 'request',a.call('search/dependency',nextstate,g,child,a.seq(),a.seq(),a.seq(child))
        if child.kind!='tuple':raise Invalid('request vector')
        if not child.args:
            new=match(a,pw,a.seq(),match(a,pv,a.seq(),env))
            return 'continue',a.call('search/continuation',t,r,remain,new)
        return 'request',a.call('search/dependency',nextstate,g,child.args[0],a.seq(),a.seq(),child)
    def fulfill(self,dep,proof):
        a=self.a;a.pay('dispatch_dependency')
        state,g,child,vs,ws,tasks=O.need(dep,'search/dependency',6)
        t,r,remain,env=O.need(state,'search/continuation',4)
        if O.need(proof,'proof/step',4)[0] is not child:raise Invalid('foreign child proof')
        arg,pv,pw=g.args;v=a.atom(True)
        if g.op=='goal/request':
            new=match(a,pw,proof,match(a,pv,v,env))
            return 'continue',a.call('search/continuation',t,r,remain,new)
        vs=a.seq(*vs.args,v);ws=a.seq(*ws.args,proof)
        if len(ws.args)<len(tasks.args):
            a.pay('request_vector_child')
            return 'request',a.call('search/dependency',state,g,tasks.args[len(ws.args)],vs,ws,tasks)
        new=match(a,pw,ws,match(a,pv,vs,env))
        return 'continue',a.call('search/continuation',t,r,remain,new)
