"""Persistent discovery over ordered integer observations. No task identifiers."""
from collections import Counter
from types import SimpleNamespace
from .b_language import Academy,O,U,Invalid,execute,chain,transform,apply,terminal,features

ARITH=('add','sub','mul','rem','quot')
COMPARE=('eq','lt','gt')


def binary(op,x,y):
    if op=='add': return x+y
    if op=='sub': return x-y
    if op=='mul': return x*y
    if op=='rem': return x%y
    if op=='quot': return x//y
    if op=='eq': return int(x==y)
    if op=='lt': return int(x<y)
    if op=='gt': return int(x>y)
    raise Invalid('unknown operator')


def scalar(p,env):
    if p.op=='lit': return p.args[0].atom
    if p.op=='port': return env[p.args[0].atom]
    x,y=p.args
    return binary(p.op,scalar(x,env),scalar(y,env))


def predict(a,m,p,n):
    if p.op=='memory':
        seed,expr=p.args
        out=list(a.value(seed))
        while len(out)<n:
            m.pay('update')
            out.append(scalar(expr,[len(out),*reversed(out[-len(seed.args):])]))
            if out[-1].bit_length()>4096: raise Invalid('growth')
        return out[:n]
    if p.op=='reduce':
        op,guard,term=p.args
        out=[]
        for i in range(1,n+1):
            value=int(op.atom=='mul')
            for j in range(1,i+1):
                m.pay('visit')
                if scalar(guard,(i,j)):
                    value=binary(op.atom,value,scalar(term,(i,j)))
            out.append(value)
        return out
    return execute(a,m,p,n)


def leaves(a,k):
    return [a.call('port',a.atom(i)) for i in range(k)]+[
        a.call('lit',a.atom(i)) for i in (0,1,2,3,4)]


def vectors(m,p,env):
    m.pay('vector',len(env))
    return tuple(scalar(p,z) for z in env)


def expand(a,m,left,right,ops,seen):
    for p,x in left:
        for q,y in right:
            for op in ops:
                m.pay('vector',len(x))
                try:
                    v=tuple(binary(op,i,j) for i,j in zip(x,y))
                except ZeroDivisionError:
                    continue
                if v not in seen:
                    seen.add(v)
                    yield a.call(op,p,q),v


def memory(a,m,data,depth,degree):
    """Enumerate transition trees. State dimension follows the largest lag."""
    # A repeated state with incompatible successors requires another
    # coordinate. The step index remains available for nonstationary laws.
    env=[(i,*reversed(data[i-depth:i])) for i in range(depth,len(data))]
    target=data[depth:]
    atoms=[(p,vectors(m,p,env)) for p in leaves(a,depth+1)]
    seen=set(v for _,v in atoms)
    levels=[atoms]
    for size in range(degree+1):
        level=[]
        for j in range(size):
            level.extend(expand(a,m,levels[j],levels[size-1-j],ARITH[:3],seen))
        if size: levels.append(level)
        for p,v in levels[size]:
            if v==target and lag(p)==depth:
                return a.call('memory',a.datum(data[:depth]),p)


def lag(p):
    if p.op=='port': return p.args[0].atom
    if p.op=='lit': return 0
    return max(map(lag,p.args))


def reduce_search(a,m,data,wide):
    """Synthesize a filter, a mapped expression and a reduction jointly."""
    env=[(i,j) for i in range(1,len(data)+1) for j in range(1,i+1)]
    atoms=[(p,vectors(m,p,env)) for p in leaves(a,2)]
    seen=set(v for _,v in atoms)
    terms=atoms+list(expand(a,m,atoms,atoms,ARITH,seen))
    tests=expand(a,m,terms if wide else atoms,atoms,COMPARE,set())
    for guard,mask in tests:
        indices=[[] for _ in data]
        for k,((i,j),on) in enumerate(zip(env,mask)):
            if on: indices[i-1].append(k)
        for op in ('add','mul'):
            for term,values in terms:
                for ids,t in zip(indices,data):
                    m.pay('reduce',1+len(ids))
                    value=int(op=='mul')
                    for k in ids:
                        value=binary(op,value,values[k])
                    if value!=t: break
                else:
                    return a.call('reduce',a.atom(op),guard,term)


def deep(lab,data,width):
    """Follow compressed residuals until four observations remain."""
    a,m=lab.a,lab.m
    frontier=[(None,[],data)]
    for _ in range(len(data)-4):
        pool=[]
        for parent,prior,v in frontier:
            for r in lab.rules:
                try: seeds,z=transform(m,r,v)
                except Invalid: continue
                m.pay('feature',5*len(z))
                path=a.call('lang/then',parent,r) if parent else r
                pool.append((path,prior+seeds,z))
        frontier=sorted(pool,key=lambda t:features(t[2])[2])[:4]
        for path,seeds,z in frontier:
            body=terminal(a,m,z,width)
            if body:
                p=apply(a,path,seeds,body)
                try:
                    if tuple(execute(a,m,p,len(data)))==data: return p
                except Invalid: pass


def abstract(a,p):
    """Lift away task-specific seeds, then expose replaceable program sites."""
    if p.op=='memory':
        return a.call('reuse/state',p.args[1])
    if p.op=='reduce':
        return a.call('reuse/filter',*p.args)
    path=[]
    while p.op=='lang/fold':
        pair,_,p=p.args
        r=a.call('lang/one',pair)
        path=a.call('lang/then',path,r) if path else r
    return a.call('reuse/residual',path,p) if path else a.call('reuse/plain',p)


def edits(a,p):
    if p.op=='lit':
        for k in range(1,7):
            if k!=p.args[0].atom: yield a.call('lit',a.atom(k))
    elif p.op!='port':
        x,y=p.args
        for q in edits(a,x): yield a.call(p.op,q,y)
        for q in edits(a,y): yield a.call(p.op,x,q)


def instantiate(lab,rule,data):
    a,m=lab.a,lab.m
    if rule.op=='reuse/state':
        expr,=rule.args
        seed=a.datum(data[:lag(expr)])
        yield a.call('memory',seed,expr)
        for q in edits(a,expr): yield a.call('memory',seed,q)
    elif rule.op=='reuse/filter':
        op,g,t=rule.args
        yield a.call('reduce',op,g,t)
        for q in leaves(a,2):
            yield a.call('reduce',op,g,q)
            yield a.call('reduce',op,g,a.call('mul',q,q))
    elif rule.op=='reuse/residual':
        r,body=rule.args
        if len(chain(r))>len(data)-4: return
        seeds,z=transform(m,r,data)
        yield apply(a,r,seeds,body)
        if len(set(z))==1:
            yield apply(a,r,seeds,a.call('lab/constant',a.atom(z[0])))
        # Use the learned trace as a generator of longer traces.
        if len(z)>4:
            for pair in dict.fromkeys(chain(r)):
                extension=a.call('lang/one',pair)
                try: extra,v=transform(m,extension,z)
                except Invalid: continue
                if len(set(v))==1:
                    inner=apply(a,extension,extra,a.call('lab/constant',a.atom(v[0])))
                    yield apply(a,r,seeds,inner)
    else:
        yield rule.args[0]


# Each entry is an independent bounded experiment. Higher levels become
# eligible only after a cheaper experiment in the same family has failed.
LIMITS={'fold':3,'state':3,'range':2}
DEFAULT={'fold':0,'state':1,'range':2}


def attempt(lab,data,family,level,rule=None):
    a,m=lab.a,lab.m
    if family=='reuse':
        try:
            for p in instantiate(lab,rule,data):
                try:
                    if tuple(predict(a,m,p,len(data)))==data: return p
                except (Invalid,ZeroDivisionError): pass
        except (Invalid,ZeroDivisionError): pass
    elif family=='fold':
        if level==1: return lab.solve(data,'narrow')
        return deep(lab,data,32 if level==2 else 600)
    elif family=='state':
        for k in range(1,min(level+1,len(data)-4)+1):
            p=memory(a,m,data,k,level)
            if p: return p
    elif family=='range':
        return reduce_search(a,m,data,level==2)
    else: raise Invalid('unknown experiment')


class Campaign:
    def __init__(self,observations,adaptive=True,reuse=True):
        self.data=[tuple(row) for row in observations]
        if any(len(row)<6 or any(type(x)!=int for x in row) for row in self.data):
            raise Invalid('integer observations required')
        self.adaptive,self.reuse=adaptive,reuse
        self.events=[]
        self.models={}
        self.library=[]
        self.cost=0
        self.done=set()
        self.wins=Counter()
        self.expense=Counter()

    def submit(self,observations):
        batch=Campaign(observations)
        self.data.extend(batch.data)

    def options(self,i):
        if i in self.models: return
        if self.reuse:
            for j in range(len(self.library)):
                if (i,'reuse',j) not in self.done:
                    yield 'reuse',j
        for family,n in LIMITS.items():
            for level in range(1,n+1):
                if (i,family,level) not in self.done:
                    yield family,level
                    break

    def priority(self,i,f,k):
        if f=='reuse':
            credit=(self.wins[f,k]+1)/(1+self.expense[f,k]/10000)
            return (0,-credit if self.adaptive else 0,i,k)
        bonus=0
        if self.adaptive:
            bonus=(self.wins[f,k]+1)/(1+self.expense[f,k]/10000)
        return (1,k-bonus,i,DEFAULT[f])

    def step(self,learn=True,cap=4000000):
        jobs=((i,f,k) for i in range(len(self.data)) for f,k in self.options(i))
        job=min(jobs,key=lambda j:self.priority(*j),default=None)
        if job is None: return False
        i,f,k=job
        m=U.Meter(cap)
        a=O.Arena(m)
        status='miss'
        p=None
        try:
            lab=Academy(a,m) if f=='fold' else SimpleNamespace(a=a,m=m)
            r=a.unpack(self.library[k]) if f=='reuse' else None
            candidate=attempt(lab,self.data[i],f,k,r)
            if candidate and tuple(predict(a,m,candidate,len(self.data[i])))==self.data[i]:
                wire=a.pack(candidate)
                proposal=a.pack(abstract(a,candidate)) if learn and self.reuse else None
                p=wire
                status='fit'
        except U.Exhausted:
            status='cap'
        self.done.add(job)
        self.cost+=m.paid
        if learn:
            self.expense[f,k]+=m.paid
            self.wins[f,k]+=int(p is not None)
        before=len(self.library)
        if p:
            self.models[i]=p
            if learn and self.reuse and proposal not in self.library:
                self.library.append(proposal)
        self.events.append([i,f,k,status,m.paid,before,len(self.library)])
        return True

    def save(self):
        return dict(data=self.data,adaptive=self.adaptive,reuse=self.reuse,
                    events=self.events,models=self.models,library=self.library,
                    expense=[[f,k,v] for (f,k),v in self.expense.items()],
                    wins=[[f,k,v] for (f,k),v in self.wins.items()])

    @classmethod
    def load(cls,obj):
        s=cls(obj['data'],obj['adaptive'],obj['reuse'])
        s.events=list(obj['events'])
        s.models={int(i):p for i,p in obj['models'].items()}
        s.library=list(obj['library'])
        s.done={tuple(z[:3]) for z in s.events}
        s.cost=sum(z[4] for z in s.events)
        for key in ('expense','wins'):
            setattr(s,key,Counter({(f,k):v for f,k,v in obj[key]}))
        return s

    def transfer(self,data,cap):
        s=Campaign([data],self.adaptive,self.reuse)
        s.library=list(self.library)
        s.wins=self.wins.copy()
        s.expense=self.expense.copy()
        while s.cost<cap and s.step(False,cap-s.cost): pass
        return s
