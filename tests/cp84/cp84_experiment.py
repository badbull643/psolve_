"""Long campaigns, independent transfers and ablations. Standard library only."""
from pathlib import Path
import json,random,hashlib
from psolve.b_campaign import Campaign,predict,O,U,Invalid
from cp84_worlds import HISTORY,TRANSFER

OUT=Path('evidence84')
NORMAL=60000
SEEDS=(0,83,183)


def digest(x):
    return hashlib.sha256(json.dumps(x,sort_keys=True,separators=(',',':')).encode()).hexdigest()


def save(name,x):
    path=OUT/(name+'.json')
    path.write_text(json.dumps(x,separators=(',',':')))
    return json.loads(path.read_text())


def obs(task,n):
    return tuple(task[2](j) for j in range(n))


def assess(wire,task,n):
    if not wire: return 'miss'
    m=U.Meter(10**8)
    a=O.Arena(m)
    try:
        values=predict(a,m,a.unpack(wire),n)
    except (ZeroDivisionError,Invalid):
        return 'undefined'
    return 'ok' if tuple(values)==obs(task,n) else 'wrong'


def exam(s,cap):
    before=digest(s.save())
    rows=[]
    for task in TRANSFER:
        child=s.transfer(obs(task,12),cap)
        wire=child.models.get(0)
        rows.append(dict(name=task[1],status=assess(wire,task,41),model=wire,
                         work=child.cost,events=child.events))
    assert before==digest(s.save())
    return dict(cap=cap,rows=rows,work=sum(r['work'] for r in rows),
                solved=sum(r['status']=='ok' for r in rows))


def tasks_for(seed):
    tasks=list(HISTORY)
    if seed: random.Random(seed).shuffle(tasks)
    return tasks


def run(seed,mode):
    tasks=tasks_for(seed)
    s=Campaign([obs(t,9) for t in tasks],mode!='static',mode!='solo')
    marks=[]
    while s.step():
        if len(s.events)%25==0:
            s=Campaign.load(save('resume',s.save()))
        if s.events[-1][3]=='fit' and len(s.models) in (8,16,24,32) and mode=='full':
            marks.append(dict(fits=len(s.models),event=len(s.events),work=s.cost,
                              library=len(s.library),exam=exam(s,NORMAL)))
    key=f'{seed}-{mode}'
    obj=save(key,s.save())
    s=Campaign.load(obj)
    history=[[t[1],assess(s.models.get(i),t,41)] for i,t in enumerate(tasks)]
    final=exam(s,NORMAL)
    record=dict(state=digest(obj),history=history,work=s.cost,marks=marks,final=final)
    print(key,len(s.events),len(s.library),s.cost,sum(x[1]=='ok' for x in history),
          [v['exam']['solved'] for v in marks],final['solved'],final['work'],flush=True)
    return record


def main():
    OUT.mkdir(exist_ok=True)
    result={'cold':{},'runs':{}}
    for cap in (NORMAL,4*NORMAL,4000000):
        v=exam(Campaign([]),cap)
        result['cold'][str(cap)]=v
        print('cold',cap,v['solved'],v['work'],flush=True)
    for seed in SEEDS:
        for mode in ('full','static','solo'):
            result['runs'][f'{seed}-{mode}']=run(seed,mode)
    (OUT/'resume.json').unlink(missing_ok=True)
    save('report',result)


if __name__=='__main__':
    main()
