"""Recompute paired results from individual submissions and frozen snapshots."""
import argparse
from collections import Counter
from pathlib import Path
import json
from run import digest, load, dump, TEST
from verify import reference


def read(folder,label):
    return list(map(json.loads,(folder/label/'rows.jsonl').read_text().splitlines()))


def audit(folder,practice):
    tasks = load(folder/'inputs.json')
    seal = load(folder/'seal.json')
    training = load(practice/'seal.json')
    assert digest(folder/'inputs.json')==seal['inputs']
    assert digest(practice/'inputs.json')==training['inputs']
    assert len(tasks)==len({q['digest'] for q in tasks})
    for q in tasks:
        assert reference(q)==q['reference']
    rows = {}
    report = dict(inputs=seal['inputs'],arms={},families={},comparisons={})
    for label,(source,_,mode) in TEST.items():
        assert digest(practice/source/'db')==training['databases'][source]
        assert digest(practice/source/'rows.jsonl')==training['receipts'][source]
        assert digest(folder/label/'rows.jsonl')==seal['receipts'][label]
        before,after = [load(p/'state.json') for p in (practice/source,folder/label)]
        assert before['digest']==after['digest']
        rr = rows[label] = read(folder,label)
        for i,(q,r) in enumerate(zip(tasks,rr,strict=True)):
            assert r['task']==q['digest'] and r['record']==str(i) and r['mode']==mode
            assert r['research']['work']==0 and r['action']=='unchanged'
            assert r['paid']==sum(r['report']['ledger'].values())<=seal['cap']
            assert r['boundary']['submissions']<=1
            if r['status'] in ('solved','wrong'):
                ok = r['answer']==q['reference'] and type(r['answer']) is int
                assert ok==(r['status']=='solved') and r['boundary']['submissions']==1
            group = report['families'].setdefault(q['family'],{})
            group.setdefault(label,Counter())[r['status']] += 1
        paid = sum(r['paid'] for r in rr)
        assert paid==after['paid']-before['paid']
        report['arms'][label] = dict(Counter(r['status'] for r in rr),paid=paid,
              paid_training=before['paid'],research_training=before['research'],
              from_open=sum(r['route']=='open' for r in rr),
              second_attempt=sum('earlier' in r['report']['routes'][0]['evidence'] for r in rr))
    for label in ('control','fixed','fresh'):
        diff = dict(gained=[],lost=[],cheaper_wins=[],same_solved=0)
        for q,r,s in zip(tasks,rows['learn'],rows[label],strict=True):
            a,b = r['status']=='solved',s['status']=='solved'
            if a!=b:
                diff['gained' if a else 'lost'].append(q['id'])
            if a and b:
                diff['same_solved'] += 1
                if r['paid']<s['paid']:
                    diff['cheaper_wins'].append(q['id'])
        report['comparisons'][label] = diff
    return report


if __name__=='__main__':
    p = argparse.ArgumentParser()
    for key in ('practice','results','out'):
        p.add_argument('--'+key,type=Path,required=True)
    a=p.parse_args()
    dump(a.out,audit(a.results,a.practice))
