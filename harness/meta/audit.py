"""Recheck isolation, exact grading, order integrity, transfers and experiment costs."""
import argparse
from collections import Counter
import json
from pathlib import Path

from run import digest, load, dump, TRAIN, TEST


def rows(folder,k):
    return list(map(json.loads,(folder/k/'rows.jsonl').read_text().splitlines()))


def verify(folder, practice):
    inputs = load(folder/'inputs.json')
    seal = load(folder/'seal.json')
    assert digest(folder/'inputs.json') == seal['inputs']
    is_train = folder == practice
    keys = None
    summary = load(folder/'summary.json')
    for k in (TRAIN if is_train else TEST):
        batch = rows(folder,k)
        assert seal['receipts'][k] == digest(folder/k/'rows.jsonl')
        info = summary[k]
        assert info['final'] == load(folder/k/'state.json')['digest']
        if not is_train:
            assert info['final']==load(practice/TEST[k][0]/'state.json')['digest']
            assert not info['research']
        assert sum(r['paid'] for r in batch)==info['paid']
        assert sum(r['research']['work'] for r in batch)==info['research']
        assert sum(r['status']=='solved' for r in batch)==info['solved']
        assert sum(r['status']=='wrong' for r in batch)==info['wrong']
        ids = [r['task'] for r in batch]
        assert len(set(ids))==len(inputs)
        if keys is None:
            keys = ids
        assert keys==ids
        for i,(r,q) in enumerate(zip(batch,inputs,strict=True)):
            assert r['record']==str(i) and r['task']==q.get('digest',r['task'])
            assert sum(r['report']['ledger'].values())==r['solve']<=seal['cap']
            assert r['paid']==r['solve']+r['research']['work']
            assert r['boundary']['submissions']<=1
            if r['status']=='solved':
                assert r['boundary']['submissions']==1
                assert r['answer']==q['reference'] and type(r['answer']) is type(q['reference'])
            if r['route']=='meta':
                candidate = r['report']['routes'][0]
                ev = candidate['evidence']
                assert candidate['check']=='pass' and ev['task']==r['task']
                assert ev['order']==[s[0] for s in ev['contractions']]
                assert sorted(ev['order'])==list(range(len(ev['order'])))
                assert sum(candidate['ledger'].values()) == candidate['paid']
            if 'meta' in r['research']:
                study = r['research']['meta']
                assert study['work']==sum(study['ledger'].values())
    return set(keys)


def execution(r):
    ledger = r['report']['routes'][0]['ledger']
    return sum(ledger.get(k,0) for k in ('combine','read_factor','reduce','partition','output_cell','final'))


def audit(folder,practice):
    old = verify(practice,practice)
    assert old.isdisjoint(verify(folder,practice))
    questions = load(folder/'inputs.json')
    assert set(q['family'] for q in questions).isdisjoint(q['family'] for q in load(practice/'inputs.json'))
    out = {}
    answers = {}
    for arm in TEST:
        data = rows(folder,arm)
        answers[arm] = {r['task'] for r in data if r['status']=='solved'}
        summary = Counter({q['family']:0 for q in questions})
        summary.update(q['family'] for q,r in zip(questions,data) if r['status']=='solved')
        out[arm] = dict(solved=len(answers[arm]),by_family=dict(summary),
                        wrong=sum(r['status']=='wrong' for r in data), work=sum(r['paid'] for r in data),
                        gained=len(answers[arm]-answers['control']),lost=len(answers['control']-answers[arm]))
    details = Counter()
    for x,y in zip(rows(folder,'learn'),rows(folder,'static')):
        if x['route']!='meta':
            continue
        ev = x['report']['routes'][0]['evidence']
        assert ev['origin']=='acquired' and ev['new_task']
        events = [e for e in ev['experiments'] if 'interventions' in e]
        details['applications'] += 1
        details['experimented'] += bool(events)
        details['generated_more_than_two'] += any(e['interventions']>2 for e in events)
        details['selected_new'] += any(e['invented'] for e in events)
        details['blend'] += ev['question'].startswith('blend(')
        if y['route']=='meta':
            details['both_checked'] += 1
            details['new_cheaper_execution'] += execution(x)<execution(y)
            details['new_cheaper_net'] += x['paid']<y['paid']
            details['execution'] += execution(x)
            details['static_execution'] += execution(y)
            details['different_order'] += ev['order']!=y['report']['routes'][0]['evidence']['order']
    return dict(inputs=digest(folder/'inputs.json'),cap=load(folder/'seal.json')['cap'],
                comparisons=out, experiments=details)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Do not disable assertions')
    p = argparse.ArgumentParser()
    for name in ('practice','results','out'):
        p.add_argument('--'+name,type=Path,required=True)
    args = p.parse_args()
    dump(args.out,audit(args.results,args.practice))
