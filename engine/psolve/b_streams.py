"""Optional expansion after ordinary campaigns stall. Compose two streams
with a learned elementwise operation, a reduction and an output coordinate."""
from fractions import Fraction
from .b_campaign import Campaign,O,U,Invalid,predict,binary
from .b_language import invent,L


def combine(m,op,reduce,weights,history):
    total=int(reduce=='mul')
    for w,h in zip(weights,history,strict=True):
        m.pay('combine')
        total=binary(reduce,total,binary(op,w,h))
        if abs(total).bit_length()>4096:
            raise Invalid('aggregate too large')
    return total


def run(a,m,p,n):
    if p.op!='stream/program':
        return predict(a,m,p,n)
    source,start,reverse,op,red,pair,seed=p.args
    weights=run(a,m,source,n-1+start.atom) if n>1 else []
    if any(w.denominator!=1 for w in weights): raise Invalid("noninteger source")
    weights=list(map(int,weights))
    seq=[seed.atom]
    for i in range(1,n):
        w=weights[start.atom:i+start.atom]
        z=combine(m,op.atom,red.atom,w,seq[::-1] if reverse.atom else seq)
        x=L.run(m,pair.args[1],(i,z)) if pair.op else z
        if x.denominator!=1: raise Invalid('noninteger')
        seq.append(int(x))
    return seq


def synthesize(a,m,source,data):
    weights=run(a,m,source,len(data))
    if any(w.denominator!=1 for w in weights): return
    weights=list(map(int,weights))
    targets={tuple(data[1:]):a.atom(None)}
    for pair in invent(a,m):
        try:
            vals=tuple(L.run(m,pair.args[0],(i,x)) for i,x in enumerate(data) if i)
            if all(L.run(m,pair.args[1],(i,x))==data[i] for i,x in enumerate(vals,1)):
                targets.setdefault(vals,pair)
        except Invalid: pass
    for start in (0,1):
        for rev in (False,True):
            for op in ('add','sub','mul'):
                for red in ('add','mul'):
                    result=[]
                    try:
                        for i in range(1,len(data)):
                            h=data[:i]
                            result.append(combine(m,op,red,weights[start:i+start],
                                                  h[::-1] if rev else h))
                    except Invalid: continue
                    pair=targets.get(tuple(result))
                    if pair is not None:
                        yield a.call('stream/program',source,a.atom(start),a.atom(rev),
                                     a.atom(op),a.atom(red),pair,a.atom(data[0]))


class Streams(Campaign):
    """Every new fit becomes an eligible parent for every still-open task."""
    def options(self,i):
        yield from super().options(i)
        if i not in self.models:
            for j in sorted(self.models):
                if (i,'stream',j) not in self.done:
                    yield 'stream',j

    def priority(self,i,f,k):
        if f=='stream': return (2,0,i,k)
        return super().priority(i,f,k)

    def step(self,learn=True,cap=4000000):
        jobs=((i,f,k) for i in range(len(self.data)) for f,k in self.options(i))
        job=min(jobs,key=lambda j:self.priority(*j),default=None)
        if job is None: return False
        i,f,k=job
        if f!='stream': return super().step(learn,cap)
        m=U.Meter(cap)
        a=O.Arena(m)
        status='miss'
        try:
            parent=a.unpack(self.models[k])
            for p in synthesize(a,m,parent,self.data[i]):
                if tuple(run(a,m,p,len(self.data[i])))==self.data[i]:
                    self.models[i]=a.pack(p)
                    status='fit'
                    break
        except U.Exhausted:
            status='cap'
        except Invalid:
            status='undefined'
        self.done.add(job)
        self.cost+=m.paid
        self.events.append([i,f,k,status,m.paid,len(self.library),len(self.library)])
        return True
