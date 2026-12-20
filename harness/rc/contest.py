"""Isolated paired replay diagnostic. Inject a supplied rival, never a grade."""
from pathlib import Path
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT),str(ROOT/'harness/openlab')]
from tests.test_rc import rival
from openlab import evolve, lab
import confirm
import draw


def main():
    draw.FAMILIES = (confirm.intervals,confirm.ripple,confirm.packages,
                     confirm.divisors,confirm.saturation,confirm.middle)
    tasks,_ = draw.build(3831914955662643555,[])
    cases = [x for x in tasks if x['family']=='saturation']
    rows = []
    for prev,x in zip(cases[-1:]+cases[:-1],cases):
        for shared in (False,True):
            d = lab.initial()
            d['turn'] = 1
            d['history'] = [dict(mission=prev['mission'], witnesses=[], task=prev['digest'])]
            m = x['mission']
            parent,_ = lab.attempt(m,d,140000)
            log = evolve.study(d,m,parent,[rival()],1800000,shared=shared)
            r,_ = lab.attempt(m,d,140000)
            assert log['work']==sum(log['ledger'].values())
            rows.append(dict(task=x['id'],shared=shared,study=log['work'],
                             picked=d['agent']==rival(), correct=r.get('answer')==x['reference']))
    print(json.dumps(rows,indent=2,sort_keys=True))


if __name__=='__main__':
    main()
