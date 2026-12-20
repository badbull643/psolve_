"""Post hoc sensitivity check. Reverse the same training tasks and reopen failures.

Run on new databases before touching the locked test questions. Three study
slices per worker, with the original per-slice cap. No per-task hints.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import subprocess
import sys

from campaign import ROOT, algebra, dump


def measure(out, mode, seed):
    out.mkdir()
    train, test = algebra(seed)
    train.reverse()
    cmd = [sys.executable, str(ROOT/'solve.py'), 'research', '--db', str(out/'worker.db')]

    def call(*args):
        raw = subprocess.check_output(cmd + list(args), text=True, cwd=ROOT)
        return list(map(json.loads, raw.splitlines()))

    def batch(name, questions, arm, research):
        path = out/(name+'.jsonl')
        path.write_text(''.join(json.dumps(r)+'\n' for r in questions))
        data = call('--queue', str(path), '--mode', arm, '--per-task', '100000', '--details',
                    '--budget', str(100000*len(questions)+research), '--research-budget', str(research),
                    '--horizon', '64')
        for r, q in zip(data, questions, strict=True):
            assert r['record'] == q['id'] and r['boundary']['submissions'] <= 1
            assert r['status'] in ('solved','unsolved')
            if r['status'] == 'solved':
                assert type(r['answer']) is int and r['answer'] == q['reference']
        dump(out/(name+'.json'), data)
        return data

    initial = batch('train', train, mode, 540000)
    extra = []
    for _ in range(3):
        if not call('--status')[0]['inventory']['research']['pending']:
            break
        extra.extend(call('--study','--mode',mode,'--budget','180000'))
    dump(out/'study.json', extra)
    status = call('--status')[0]
    result = batch('test', test, 'frozen', 0)
    final = call('--status')[0]
    assert final['digest'] == status['digest']
    assert final['paid'] == sum(r['paid'] for r in initial+extra+result)
    return dict(train=sum(r['paid'] for r in initial), extra=sum(r['paid'] for r in extra),
                test=sum(r['paid'] for r in result), solved=sum(r['status']=='solved' for r in result),
                total=final['paid'], outcomes=[r['research']['events'][-1]['action'] for r in extra])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--seed', type=int, required=True)
    args = p.parse_args()
    folder = args.out.resolve()
    folder.mkdir(parents=True)
    results = {mode: measure(folder/mode,mode,args.seed) for mode in ('full','flat')}
    dump(folder/'summary.json',results)
    print(results)
