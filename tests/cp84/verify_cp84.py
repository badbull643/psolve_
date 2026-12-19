"""Re-evaluate saved programs independently of the training interpreter."""
import json,operator,math
from fractions import Fraction
from collections import Counter
from cp84_experiment import OUT,TRANSFER,obs,tasks_for,digest,O,SEEDS,NORMAL

OPS=dict(add=operator.add,sub=operator.sub,mul=operator.mul,div=operator.truediv,
         rem=operator.mod,quot=operator.floordiv,eq=operator.eq,lt=operator.lt,gt=operator.gt)


def check(value):
    if not value: raise ValueError('inconsistent evidence')


def expr(p,env):
    if p.op in ('port','lab/read'): return env[p.args[0].atom]
    if p.op in ('lit','lab/constant'): return Fraction(p.args[0].atom)
    return OPS[p.op](*(expr(q,env) for q in p.args))


def series(p,n):
    if p.op=='memory':
        initial,body=p.args
        seq=[Fraction(q.atom) for q in initial.args]
        for i in range(len(seq),n):
            seq.append(expr(body,[i,*reversed(seq)]))
        return seq
    if p.op=='reduce':
        op,condition,body=p.args
        agg={'add':sum,'mul':math.prod}[op.atom]
        return [agg(expr(body,(i,j)) for j in range(1,i+1) if expr(condition,(i,j)))
                for i in range(1,n+1)]
    if p.op=='lang/fold':
        pair,seed,body=p.args
        seq=[Fraction(seed.atom)]
        for y in series(body,n-1):
            seq.append(expr(pair.args[1],(seq[-1],y)))
        return seq
    return [expr(p,(Fraction(i),)) for i in range(n)]


def verify_model(task,wire,status,start):
    if wire is None:
        check(status=='miss')
        return
    p=O.Arena().unpack(wire)
    check(tuple(series(p,start))==obs(task,start))
    try:
        ok=tuple(series(p,41))==obs(task,41)
    except ZeroDivisionError:
        check(status=='undefined')
        return
    check(status==('ok' if ok else 'wrong'))


def audit_exam(v,counts):
    check(len(v['rows'])==len(TRANSFER))
    for row,task in zip(v['rows'],TRANSFER):
        check(row['name']==task[1])
        verify_model(task,row['model'],row['status'],12)
        check(row['work']==sum(e[4] for e in row['events'])<=v['cap'])
        check(all(e[5]==e[6] for e in row['events']))
        counts['transfers']+=1
        counts['transfer actions']+=len(row['events'])
    check(v['solved']==sum(row['status']=='ok' for row in v['rows']))
    check(v['work']==sum(row['work'] for row in v['rows']))


def read(key):
    return json.loads((OUT/(key+'.json')).read_text())


def main():
    r=read('report')
    counts=Counter()
    for cap in (NORMAL,4*NORMAL,4000000):
        audit_exam(r['cold'][str(cap)],counts)
    for seed in SEEDS:
        tasks=tasks_for(seed)
        for mode in ('full','static','solo'):
            key=f'{seed}-{mode}'
            run=r['runs'][key]
            s=read(key)
            check(digest(s)==run['state'])
            check(len(s['data'])==len(tasks)==len(run['history']))
            finished=set()
            tried=set()
            size=0
            for i,f,k,status,c,before,after in s['events']:
                check(i not in finished and (i,f,k) not in tried)
                check(before==size and after-before in (0,1) and c>0)
                if f=='reuse': check(0<=k<before)
                if status=='fit': finished.add(i)
                else: check(before==after)
                tried.add((i,f,k))
                size=after
                counts['research actions']+=1
            check(size==len(s['library']))
            check(finished==set(map(int,s['models'])))
            check(run['work']==sum(e[4] for e in s['events']))
            for i,t in enumerate(tasks):
                check(tuple(s['data'][i])==obs(t,9))
                name,status=run['history'][i]
                check(name==t[1])
                verify_model(t,s['models'].get(str(i)),status,9)
                counts['historical attempts']+=1
            for mark in run['marks']:
                check(mark['fits']==sum(e[3]=='fit' for e in s['events'][:mark['event']]))
                audit_exam(mark['exam'],counts)
            audit_exam(run['final'],counts)
    print(dict(counts))


if __name__=='__main__':
    main()
