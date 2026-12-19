"""Freeze the exam first. Only then release its prefixes for continued learning."""
from cp84_experiment import (Campaign,OUT,SEEDS,TRANSFER,save,exam,obs,assess,digest)
from verify_cp84 import read,check,audit_exam,verify_model,Counter

LARGE=4000000


def extend(seed):
    base=read(f'{seed}-full')
    s=Campaign.load(base)
    frozen=exam(s,LARGE)
    print('frozen',seed,frozen['solved'],frozen['work'],flush=True)
    cut=len(s.data)
    start=len(s.events)
    s.submit([obs(t,12) for t in TRANSFER])
    while s.step():
        if len(s.events)%25==0:
            s=Campaign.load(save('resume_long',s.save()))
    history=[assess(s.models.get(cut+i),t,41) for i,t in enumerate(TRANSFER)]
    obj=save(f'{seed}-continued',s.save())
    print('continued',seed,len(s.events)-start,len(s.library),history.count('ok'),
          s.cost-sum(e[4] for e in base['events']),flush=True)
    return dict(frozen=frozen,continued=history,hash=digest(obj))


def verify():
    result=read('long')
    counts=Counter()
    for seed in SEEDS:
        rec=result[str(seed)]
        audit_exam(rec['frozen'],counts)
        check(rec['frozen']['cap']==LARGE)
        old=read(f'{seed}-full')
        s=read(f'{seed}-continued')
        check(s['events'][:len(old['events'])]==old['events'])
        check(s['library'][:len(old['library'])]==old['library'])
        check(digest(s)==rec['hash'])
        check(all(s['models'][k]==v for k,v in old['models'].items()))
        cut=len(old['data'])
        check(len(s['data'])==cut+len(TRANSFER))
        for j,t in enumerate(TRANSFER):
            i=cut+j
            check(tuple(s['data'][i])==obs(t,12))
            verify_model(t,s['models'].get(str(i)),rec['continued'][j],12)
            counts['continued']+=1
            if str(i) not in s['models']:
                used={e[2] for e in s['events'] if e[:2]==[i,'reuse']}
                check(used==set(range(len(s['library']))))
        counts['additional actions']+=len(s['events'])-len(old['events'])
    print(dict(counts))


if __name__=='__main__':
    save('long',{seed:extend(seed) for seed in SEEDS})
    (OUT/'resume_long.json').unlink(missing_ok=True)
    verify()
