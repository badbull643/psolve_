"""Run one integrated campaign or resume a trusted checkpoint."""
import argparse,json
from pathlib import Path
from psolve.b_streams import Streams
from cp84_worlds import HISTORY,TRANSFER
from cp84_streams import EXTRA,independent
from cp84_experiment import obs,O


def default_data():
    return [obs(t,9) for t in HISTORY]+[obs(t,12) for t in TRANSFER+EXTRA]


def write(path,s):
    tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(s.save(),separators=(',',':')))
    tmp.replace(path)


def audit(s):
    if default_data()!=s.data:
        raise ValueError('expected the bundled observations')
    solved_ids=set()
    seen=set()
    for i,f,k,status,cost,before,after in s.events:
        if i in solved_ids or (i,f,k) in seen or cost<=0:
            raise ValueError('invalid event')
        if f=='stream' and k not in solved_ids:
            raise ValueError('missing parent')
        if f=='reuse' and not 0<=k<before:
            raise ValueError('unavailable strategy')
        if status=='fit':
            solved_ids.add(i)
            if f=='stream':
                a=O.Arena()
                if a.unpack(s.models[i]).args[0] is not a.unpack(s.models[k]):
                    raise ValueError('wrong source')
        seen.add((i,f,k))
    if solved_ids!=set(s.models):
        raise ValueError('inconsistent model list')
    tasks=HISTORY+TRANSFER+EXTRA
    for group in (HISTORY,TRANSFER,EXTRA):
        solved=[]
        for t in group:
            i=tasks.index(t)
            if i in s.models:
                p=O.Arena().unpack(s.models[i])
                try:
                    if tuple(independent(p,81))==obs(t,81): solved.append(t)
                except ZeroDivisionError: pass
        print(len(solved),'/',len(group),'open or wrong',[t[1] for t in group if t not in solved])


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--resume',type=Path)
    parser.add_argument('--input',type=Path,help='JSON array of integer prefixes')
    parser.add_argument('--out',type=Path,default=Path('campaign84.json'))
    parser.add_argument('--steps',type=int,help='optional maximum number of new actions')
    parser.add_argument('--audit',action='store_true',help='for the built-in campaign only')
    args=parser.parse_args()
    if args.resume:
        s=Streams.load(json.loads(args.resume.read_text()))
    else:
        s=Streams([] if args.input else default_data())
    if args.input: s.submit(json.loads(args.input.read_text()))
    start=len(s.events)
    while args.steps is None or len(s.events)-start<args.steps:
        if not s.step(): break
        if len(s.events)%50==0:
            write(args.out,s)
            s=Streams.load(json.loads(args.out.read_text()))
    write(args.out,s)
    print(len(s.events),'actions,',len(s.models),'fits,',s.cost,'units')
    if args.audit: audit(s)


if __name__=='__main__':
    main()
