"""Audit a local discovery campaign and summarize each group separately."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import argparse
import json

import campaign as C
from run_trial import KEYS, MASKS, SCREENED, PARTITIONS, OBSERVATIONS
from references import answers
from psolve import base_objects as O
from psolve.universal_discovery import Meter


def check(ok, label):
    if not ok:
        raise ValueError(str(label))


def verify(directory):
    def read(name):
        return json.loads((directory/(name+'.json')).read_text())

    meta = read('run')
    check(meta['budget'] == C.CAP and meta['runtime'] in (MASKS, SCREENED, PARTITIONS, OBSERVATIONS), 'unrecognized runtime')
    check(meta['harness'] == sha256(Path(C.__file__).read_bytes()).hexdigest(), 'campaign changed')
    for path, h in read('hashes').items():
        check(Path(path).name == path and sha256((directory/path).read_bytes()).hexdigest() == h, path)

    draws = list(C.questions(meta['salt']))
    refs = answers()
    for label, m, spec in draws:
        check(read(label) == m, label)
        refs[label] = C.reference(label, m, spec)
    scores, predictions = read('scores'), read('predictions')
    check(len(predictions) == len(refs)*len(C.ARMS), 'number of runs')
    pairs = {(k, a) for k in refs for a in C.ARMS}
    memory = C.mp.memory()
    for k, arm, report in predictions:
        pairs.remove((k, arm))
        row = scores[k][arm]
        check(report['record'] == k and report['arm'] == 'strict', k)
        check(report['boundary']['submissions'] == report['boundary']['paid'] == 0, k)
        check(sum(report['ledger'].values()) == report['paid'] == row['paid'] <= C.CAP, k)
        check(report['task_digest'] == row['task'] == scores[k]['cold']['task'], k)
        check(report['budget'] == C.CAP and not any(r['status'] == 'error' for r in report['routes']), k)
        candidate = C.first(report)
        verdict = 'abstain' if candidate is None else 'correct' if type(candidate) is int and candidate == refs[k] else 'wrong'
        check(row['prediction'] == candidate and row['reference'] == refs[k] and row['status'] == verdict, k)
        route = report['routes'][0]
        check(row['route_work'] == route['paid'], k)
        evidence = route['evidence']
        if 'ledger' in evidence:
            check(sum(evidence['ledger'].values())+evidence['probe_work'] == route['paid'], k)
        for op in evidence.get('operations', []):
            if op['goal'] != 'forbidden mask' or not op.get('accepted'):
                continue
            check(arm != 'incumbent', k)
            check(arm != 'literal' or not op['synthesized'], k)
            allowed = {v['id'] for v in memory['operations']} if arm == 'carried' else set()
            check(set(op['parents']) <= allowed, k)
            check(not op['reused'] or arm == 'carried', k)
            meter = Meter(C.CAP)
            arena = O.Arena(meter)
            tree = arena.unpack(op['program'])
            check(C.mp.digest(arena.pack(tree)) == op['id'], k)
            n = op['inputs']
            table = C.mp.interpret(tree, dict(zip('abcd', C.mp.columns(n))), (1 << (1 << n))-1, meter)
            check(table == op['table'], k)
        if k.startswith('practice') and arm == 'carried':
            C.mp.learn(memory, report)
    check(not pairs and memory == read('memory'), 'incomplete replay or incorrect library')
    print('salt', meta['salt'])
    for name, keys in [('practice', ['practice2','practice3']),
                       ('related', [k for k, _, _ in draws[2:8]]),
                       ('mixed', [k for k, _, _ in draws[8:]]), ('historical', KEYS)]:
        for arm in C.ARMS:
            group = [scores[k][arm] for k in keys]
            print(name, arm, dict(Counter(r['status'] for r in group)),
                  'route', sum(r['route_work'] for r in group), 'total', sum(r['paid'] for r in group))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    verify(parser.parse_args().directory)
