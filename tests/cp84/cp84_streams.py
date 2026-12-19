"""Exploratory extension. No future labels are sent to the learner."""
from math import comb,factorial
from cp84_experiment import save,obs,SEEDS,TRANSFER,O,U,Invalid,tasks_for
from verify_cp84 import read,check,series,expr
from psolve.b_streams import Streams,run,synthesize
import operator,math


def pieces(n,weight):
    counts=[1]
    for i in range(1,n+1):
        counts.append(sum(counts[i-k]*weight(k) for k in range(1,i+1)))
    return counts[n]


def distinct(n):
    v=[1]+[0]*n
    for i in range(1,n+1):
        for j in range(n,i-1,-1):
            v[j]+=v[j-i]
    return v[n]


def bell(n):
    v=[1]
    for i in range(n):
        v.append(sum(comb(i,k)*v[k] for k in range(i+1)))
    return v[n]


EXTRA=[
 ('geometry','square tiles',lambda n:pieces(n,lambda k:k*k)),
 ('sets','nonempty subsets per block',lambda n:pieces(n,lambda k:2**k-1)),
 ('graphs','edge per block',lambda n:pieces(n,lambda k:comb(k,2))),
 ('logic','ternary blocks',lambda n:pieces(n,lambda k:3**k)),
 ('counting','permuted blocks',lambda n:pieces(n,factorial)),
 ('number theory','divisor-decorated blocks',lambda n:pieces(n,lambda k:sum(k%j==0 for j in range(1,k+1)))),
 ('counting','distinct parts',distinct),
 ('counting','Bell numbers',bell),
 ('geometry','central binomial',lambda n:comb(2*n,n)),
 ('dynamics','quadratic iteration modulo 101',lambda n:iterate(n))]


def iterate(n):
    x=1
    for _ in range(n): x=(x*x+1)%101
    return x


def independent(p,n):
    if p.op!='stream/program': return series(p,n)
    parent,offset,reverse,operation,reduction,pair,seed=p.args
    weights=independent(parent,n)[offset.atom:]
    fn={'add':operator.add,'sub':operator.sub,'mul':operator.mul}[operation.atom]
    agg={'add':sum,'mul':math.prod}[reduction.atom]
    result=[seed.atom]
    for i in range(1,n):
        value=agg(fn(weights[j],result[i-1-j if reverse.atom else j]) for j in range(i))
        result.append(expr(pair.args[1],(i,value)) if pair.op else value)
    return result


def probe(state,t,skip=None):
    # Isolate stream synthesis using only the 37 historical source programs.
    paid=0
    prefix=obs(t,12)
    for k in sorted(state.models):
        if k==skip: continue
        m=U.Meter(10**7)
        a=O.Arena(m)
        try:
            for p in synthesize(a,m,a.unpack(state.models[k]),prefix):
                if tuple(run(a,m,p,len(prefix)))==prefix:
                    wire=a.pack(p)
                    return dict(source=k,work=paid+m.paid,model=wire)
        except Invalid: pass
        paid+=m.paid
    return dict(source=None,work=paid,model=None)


def experiment(seed):
    historical=Streams.load(read(f'{seed}-full'))
    state=Streams.load(read(f'{seed}-continued'))
    while state.step(): pass
    start=len(read(f'{seed}-continued')['events'])
    target=next(t for t in TRANSFER if t[1]=='partitions')
    selected=probe(historical,target)
    without=probe(historical,target,selected['source'])
    extra=[probe(historical,t) for t in EXTRA]
    record=dict(events=state.events[start:],models=state.models,
                isolated=selected,removed=without,extra=extra)
    return record


def verify():
    doc=read('streams')
    for seed in SEEDS:
        v=doc[str(seed)]
        tasks=tasks_for(seed)+TRANSFER
        base=read(f'{seed}-full')['models']
        check(len(v['models'])==len(tasks))
        for i,t in enumerate(tasks):
            p=O.Arena().unpack(v['models'][str(i)])
            check(tuple(independent(p,41))==obs(t,41))
        t=next(t for t in TRANSFER if t[1]=='partitions')
        row=v['isolated']
        check(v['removed']['model'] is None)
        check(row['model']==v['models'][str(tasks.index(t))])
        check(tuple(independent(O.Arena().unpack(row['model']),81))==obs(t,81))
        check(len(v['extra'])==len(EXTRA))
        passed=[]
        for task,r in [(t,row),*zip(EXTRA,v['extra'])]:
            if r['model'] is None: continue
            a=O.Arena()
            p=a.unpack(r['model'])
            check(a.pack(p.args[0])==base[str(r['source'])])
            values=independent(p,41)
            check(tuple(values[:12])==obs(task,12))
            if tuple(values)==obs(task,41): passed.append(task[1])
        print(seed,len(v['events']),tasks[row['source']][1],passed)


if __name__=='__main__':
    save('streams',{s:experiment(s) for s in SEEDS})
    verify()
