"""Verify paired receipts, isolation, per-phase accounting and disjoint IDs by B content."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from campaign import ARMS, dump, rows


def load(path):
    return json.loads(path.read_text())


def audit(folder):
    summary = load(folder/'summary.json')
    spec = load(folder/'freeze.json')
    totals = {}
    control = {}
    tasks = set()
    for phase, expected in zip(('train', 'test'), spec['inputs'], strict=True):
        path = folder/(phase+'.json')
        assert sha256(path.read_bytes()).hexdigest() == expected
        questions = load(path)
        for arm in ARMS:
            info = summary[arm][phase]
            data = rows(folder/arm/(phase+'.jsonl'))
            assert info['n'] == len(data) == len(questions)
            assert sum(r['paid'] for r in data) == info['paid']
            assert sum(r['research']['work'] for r in data) == info['research']
            states = Counter(r['status'] for r in data)
            assert states['solved'] == info['solved'] and states['wrong'] == info['wrong']
            assert sum(r['route']=='inquiry' for r in data) == info['inquiry']
            assert info['digest'] == summary[arm]['train']['digest']
            assert load(folder/arm/(phase+'.state.json'))['digest'] == info['digest']
            if phase == 'test':
                assert info['research'] == 0
            for r, q in zip(data, questions, strict=True):
                assert r['record']==q['id'] and r['task']==q.get('digest', r['task'])
                assert r['boundary']['submissions'] <= 1
                assert r['paid']==r['solve']+r['research']['work']
                assert sum(r['report']['ledger'].values()) == r['solve'] <= spec['cap']
                if r['status']=='solved':
                    assert r['boundary']['submissions']==1
                    assert type(r['answer']) is type(q['reference']) and r['answer']==q['reference']
                if r['route']=='inquiry':
                    ev = r['report']['routes'][0]['evidence']
                    assert ev['proof'] and ev['task']==r['task']
                    if phase=='test' and arm!='fresh':
                        assert ev['novel'] and ev['source'] in tasks
            if arm == 'rc1':
                control[phase] = data
                keys = {r['task'] for r in data}
                assert len(keys)==len(data) and tasks.isdisjoint(keys)
                if phase=='train':
                    tasks.update(keys)
            assert [r['task'] for r in data] == [r['task'] for r in control[phase]]
            ref = {r['task'] for r in control[phase] if r['status']=='solved'}
            solved = {r['task'] for r in data if r['status']=='solved'}
            totals.setdefault(arm,{})[phase] = dict(n=len(data),solved=len(solved),
                wrong=states['wrong'], abstained=states['unsolved'], gained=len(solved-ref),
                lost=len(ref-solved), paid=info['paid'], research=info['research'], inquiry=info['inquiry'])
    return dict(spec=spec, results=totals)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('folder', type=Path)
    p.add_argument('--out', type=Path, required=True)
    args = p.parse_args()
    if not __debug__:
        raise RuntimeError('assertions must be enabled')
    dump(args.out, audit(args.folder))
