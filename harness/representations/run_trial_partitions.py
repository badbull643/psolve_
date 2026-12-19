"""Same starting policy and task budget for all arms. Grade after predictions."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from pathlib import Path
import argparse
import json
import secrets
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OLD = HERE.parent/'invention'
sys.path[:0] = [str(ROOT), str(HERE.parent/'integrated'), str(OLD)]
import solve
import mask_programs
from run_trial import first, KEYS, BUDGET, STATE, dump, fingerprint, validate
from harness.representations.draw import generate, practice
from harness.representations.audit import audit, check

ARMS = ('off', 'average', 'single', 'search', 'carried')


def predict(job):
    label, arm, path, memory = job
    mode = 'search' if arm == 'carried' else arm
    report = solve.run(path, BUDGET, state=solve.STATE.load(STATE), max_submissions=0,
                       memory=memory if arm == 'carried' else mask_programs.memory(),
                       record=label, representation=mode)
    return label, arm, report


def measure(report, ref):
    check(report['boundary']['paid'] == report['boundary']['submissions'] == 0, 'boundary')
    check(0 <= report['paid'] == sum(report['ledger'].values()) <= BUDGET, 'budget')
    check(all(t['status'] != 'error' for t in report['routes']), 'route exception')
    route = report['routes'][0]
    e = route['evidence']
    if 'ledger' in e:
        check(sum(e['ledger'].values())+e['probe_work'] == route['paid'], 'route charges')
    system = e.get('details', {}).get('partition_system', {})
    op = next((o for o in e.get('operations', []) if o['goal'] == 'weighted coordinate partitions'), {})
    if system and route['status'] == 'candidate':
        audit(e, route['answer'])
    value = first(report)
    status = 'abstain' if value is None else 'correct' if type(value) is int and value == ref else 'wrong'
    return dict(status=status, prediction=value, reference=ref, task=report['task_digest'],
                work=report['paid'], first_route=route['paid'], accepted=op.get('accepted', False),
                tried=op.get('tested', 0), reused=op.get('reused', False),
                extensions=len(system.get('extensions', [])), cases=system.get('cases', 0))


def score(out):
    from references import answers
    from harness.representations.reference import reference
    meta = json.loads((out/'run.json').read_text())
    questions = dict(generate(meta['salt']))
    refs = answers()
    for k, m in questions.items():
        check(json.loads((out/(k+'.json')).read_text()) == m, k)
        refs[k] = reference(k, m)
    data = json.loads((out/'predictions.json').read_text())
    scores = {}
    for k, arm, r in data:
        check(r['record'] == k and arm in ARMS, 'wrong job')
        bucket = scores.setdefault(k, {})
        check(arm not in bucket, 'duplicate')
        bucket[arm] = measure(r, refs[k])
    check(set(scores) == set(refs), 'incomplete suite')
    for k, d in scores.items():
        check(set(d) == set(ARMS) and len({r['task'] for r in d.values()}) == 1, k)
    train = json.loads((out/'practice_report.json').read_text())
    check(json.loads((out/'practice.json').read_text()) == practice(), 'practice input')
    book = mask_programs.memory()
    mask_programs.learn(book, train)
    check(mask_programs.memory(out/'memory.json') == book, 'practice library')
    print('practice', measure(train, reference('practice', practice())))
    for group in ('historical', 'weak', 'strict', 'grid', 'blocks'):
        for arm in ARMS:
            rows = [d[arm] for k, d in scores.items() if (k in KEYS if group == 'historical' else k.startswith(group))]
            print(group, arm, dict(Counter(r['status'] for r in rows)),
                  'using joins', sum(r['extensions'] > 0 for r in rows),
                  'reused', sum(r['reused'] for r in rows), 'route units', sum(r['first_route'] for r in rows))
    return scores


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--salt')
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    validate()
    out = args.out
    digest = lambda p: sha256(p.read_bytes()).hexdigest()
    source = {p.name: digest(p) for p in HERE.glob('*.py')}
    if args.verify:
        meta = json.loads((out/'run.json').read_text())
        check(meta['runtime'] == fingerprint() and meta['harness'] == source, 'source changed')
        manifest = json.loads((out/'hashes.json').read_text())
        required = {'run', 'practice', 'practice_report', 'memory', 'predictions', 'scores'}
        required.update(k for k, _ in generate(meta['salt']))
        check(meta['budget'] == BUDGET and set(manifest) == {k+'.json' for k in required}, 'manifest')
        for name, expected in manifest.items():
            check(Path(name).name == name and digest(out/name) == expected, name)
        check(score(out) == json.loads((out/'scores.json').read_text()), 'results changed')
        return
    out.mkdir(parents=True, exist_ok=False)
    salt = args.salt or secrets.token_hex(8)
    dump(out/'run.json', dict(runtime=fingerprint(), harness=source, budget=BUDGET, salt=salt))
    print('salt', salt, flush=True)
    dump(out/'practice.json', practice())
    memory = mask_programs.memory()
    _, _, train = predict(('practice', 'search', out/'practice.json', memory))
    mask_programs.learn(memory, train)
    dump(out/'practice_report.json', train)
    mask_programs.save(out/'memory.json', memory)
    memory = mask_programs.memory(out/'memory.json')
    paths = {k: OLD/'missions'/(k+'.json') for k in KEYS}
    for label, m in generate(salt):
        paths[label] = out/(label+'.json')
        dump(paths[label], m)
    jobs = [(k, a, p, memory) for k, p in paths.items() for a in ARMS]
    with ProcessPoolExecutor(4) as pool:
        data = list(pool.map(predict, jobs))
    dump(out/'predictions.json', data)
    dump(out/'scores.json', score(out))
    dump(out/'hashes.json', {p.name: digest(p) for p in out.glob('*.json')})


if __name__ == '__main__':
    main()
