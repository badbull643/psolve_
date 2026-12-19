"""Paired CPU-only development campaign. Grading starts after prediction."""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import product
from pathlib import Path
import argparse
import json
import random
import secrets
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OLD = HERE.parent/'invention'
sys.path[:0] = [str(ROOT), str(HERE.parent/'integrated'), str(OLD)]
import solve
import mask_programs as mp
from run import fingerprint
from run_trial import STATE, KEYS, first
from tasks.generator import mission

CAP = 1_000_000
ARMS = ('incumbent', 'literal', 'cold', 'carried')


def dump(path, data):
    path.write_text(json.dumps(data, sort_keys=True, separators=(',', ':'))+'\n')


def even(terms):
    # A truth-table presentation. It gives the learner no named parity operator.
    clauses = []
    for values in product((False, True), repeat=len(terms)):
        if sum(values) % 2:
            parts = [f'not ({t})' if b else f'({t})' for b, t in zip(values, terms)]
            clauses.append('('+' or '.join(parts)+')')
    return ' and '.join(clauses)


def rectangle(n, upper, tests, form):
    labels = [f't[{i}]%d=={r}' for i, r in tests]
    if form == 'even':
        body = even(labels)
    else:
        a, b, c, d = labels
        body = f'(({a} or {b}) and (not ({c}) or {d}))'
    return mission(f'count(t,tuples(integers(0,n),integers(0,n)),forall(d,integers(4,h),{body}))',
                   dict(n=n, h=upper))


def questions(salt):
    rng = random.Random(salt)
    a = mission('count(p,permutations(integers(0,n-1)),forall(i,integers(0,n-1),p[p[i]]==i) and '
                'forall(i,integers(0,n-1),forall(j,integers(i+1,n-1),'
                + even(['p[i]<j', 'i<p[j]']) + ')))', dict(n=14))
    yield 'practice2', a, None
    tests = [(0, 1), (1, 2), (0, 3)]
    yield 'practice3', rectangle(200, 8, tests, 'even'), (tests, 'even')
    for j in range(12):
        form = 'even' if j < 6 else 'mixed'
        tests = [(i, r) for i in (0, 1) for r in rng.sample(range(4), 2)]
        rng.shuffle(tests)
        m = rectangle(rng.randint(180, 340), rng.randint(7, 12), tests, form)
        yield 'draw%02d'%j, m, (tests, form)


def predict(job):
    label, path, arm, library = job
    memory = {'incumbent': None, 'literal': dict(mp.memory(), mode='literal'),
              'cold': mp.memory(), 'carried': library}[arm]
    r = solve.run(path, CAP, max_submissions=0, invent=True, memory=memory,
                  state=solve.STATE.load(STATE), record=label)
    if r['boundary']['submissions'] or r['boundary']['paid'] or r['paid'] > CAP:
        raise RuntimeError('boundary or work')
    if any(t['status'] == 'error' for t in r['routes']):
        raise RuntimeError(r)
    route = r['routes'][0]
    e = route['evidence']
    if 'ledger' in e and sum(e['ledger'].values()) + e['probe_work'] != route['paid']:
        raise RuntimeError('ledger')
    return label, arm, r


def reference(label, m, spec):
    # Separate direct reference for practice. Enumerate involutions by pairing
    # the least unassigned point, checking every newly bound index pair.
    if label == 'practice2':
        n = m['parameters']['n']
        p = {}
        def count():
            if len(p) == n:
                return 1
            i = next(i for i in range(n) if i not in p)
            total = 0
            for j in range(i, n):
                if j in p:
                    continue
                p[i], p[j] = j, i
                if all((p[x] < y) == (x < p[y]) for x in p for y in p if x < y):
                    total += count()
                del p[i]
                if j != i:
                    del p[j]
            return total
        return count()
    tests, form = spec
    n, h = (m['parameters'][k] for k in ('n','h'))
    answer = 0
    for xy in product(range(n+1), repeat=2):
        for d in range(4, h+1):
            v = [xy[i] % d == r for i, r in tests]
            ok = sum(v)%2 == 0 if form == 'even' else (v[0] or v[1]) and (not v[2] or v[3])
            if not ok:
                break
        else:
            answer += 1
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', required=True, type=Path)
    parser.add_argument('--salt')
    args = parser.parse_args()
    out = args.out
    out.mkdir(parents=True, exist_ok=False)
    salt = args.salt or secrets.token_hex(8)
    meta = dict(runtime=fingerprint(), salt=salt, budget=CAP,
                harness=sha256(Path(__file__).read_bytes()).hexdigest())
    dump(out/'run.json', meta)
    draws = list(questions(salt))
    for label, m, spec in draws:
        dump(out/(label+'.json'), m)
    library = mp.memory()
    results = []
    for label, _, _ in draws[:2]:
        row = predict((label, out/(label+'.json'), 'carried', library))
        results.append(row)
        mp.learn(library, row[2])
        mp.save(out/'memory.json', library)
        library = mp.memory(out/'memory.json')
    # Compare all arms on the same ungraded draws. No library updates here.
    jobs = [(label, out/(label+'.json'), arm, library) for label, _, _ in draws
            for arm in ARMS if arm != 'carried' or not label.startswith('practice')]
    jobs += [(k, OLD/'missions'/(k+'.json'), arm, library) for k in KEYS for arm in ARMS]
    with ProcessPoolExecutor(4) as pool:
        results.extend(pool.map(predict, jobs))
    dump(out/'predictions.json', results)
    from references import answers
    refs = answers()
    refs.update({k: reference(k, m, s) for k, m, s in draws})
    summary = {}
    for label, arm, r in results:
        pred = first(r)
        verdict = 'abstain' if pred is None else 'correct' if type(pred) is int and pred == refs[label] else 'wrong'
        t = r['routes'][0]
        ops = t['evidence'].get('operations', [])
        summary.setdefault(label, {})[arm] = dict(status=verdict, prediction=pred, reference=refs[label],
            paid=r['paid'], route_work=t['paid'], task=r['task_digest'],
            circuits=[{k: o.get(k) for k in ('id','tested','parents','gates','literal_gates','fallback','reused')}
                      for o in ops if o['goal'] == 'forbidden mask'])
    for k, group in summary.items():
        if len(group) != 4 or len({v['task'] for v in group.values()}) != 1:
            raise RuntimeError(k)
    dump(out/'scores.json', summary)
    dump(out/'hashes.json', {p.name: sha256(p.read_bytes()).hexdigest() for p in sorted(out.glob('*.json'))})
    for k, group in summary.items():
        print(k, *(f"{arm} {group[arm]['status']} {group[arm]['route_work']}" for arm in ARMS))


if __name__ == '__main__':
    main()
