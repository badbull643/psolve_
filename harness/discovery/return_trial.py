"""Test transfer back to permutations at increasing sizes on a fixed grid."""
from concurrent.futures import ProcessPoolExecutor
from itertools import permutations
from pathlib import Path
import argparse

import campaign as C


def question(n):
    body = C.even(['p[i]<j', 'i<p[j]', 'i<c', 'p[i]<c'])
    term = ('count(p,permutations(integers(0,n-1)),forall(i,integers(0,n-1),p[p[i]]==i) and '
            'forall(i,integers(0,n-1),forall(j,integers(i+1,n-1),'+body+')))')
    return C.mission(term, dict(n=n, c=n//2))


def reference(n):
    def tilings(m):
        x, y = 1, 1
        for _ in range(m):
            x, y = y, x+y
        return x
    return tilings(n//2)*tilings(n-n//2)


def check_small():
    for n in range(2, 9):
        c = n//2
        count = sum(all(p[p[i]] == i for i in range(n)) and
                    all(sum((p[i]<j, i<p[j], i<c, p[i]<c)) % 2 == 0
                        for i in range(n) for j in range(i+1, n))
                    for p in permutations(range(n)))
        if count != reference(n):
            raise ValueError('reference disagreement')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    out = args.out
    out.mkdir(parents=True, exist_ok=False)
    C.dump(out/'run.json', dict(runtime=C.fingerprint(), budget=C.CAP, sizes=list(range(12, 37, 2))))
    memory = C.mp.memory()
    practice = []
    for label, m, _ in list(C.questions('fixed'))[:2]:
        path = out/(label+'.json')
        C.dump(path, m)
        row = C.predict((label, path, 'carried', memory))
        C.mp.learn(memory, row[2])
        practice.append(row)
    C.mp.save(out/'memory.json', memory)
    memory = C.mp.memory(out/'memory.json')
    jobs = []
    for n in range(12, 37, 2):
        path = out/(str(n)+'.json')
        C.dump(path, question(n))
        for arm in C.ARMS:
            jobs.append((str(n), path, arm, memory))
    with ProcessPoolExecutor(4) as pool:
        results = list(pool.map(C.predict, jobs))
    C.dump(out/'predictions.json', practice+results)
    check_small()
    rows = {}
    for k, arm, r in results:
        route = r['routes'][0]
        pred, ref = C.first(r), reference(int(k))
        status = 'abstain' if pred is None else 'correct' if type(pred) is int and pred == ref else 'wrong'
        ops = route['evidence'].get('operations', [])
        rows.setdefault(k, {})[arm] = dict(status=status, reference=ref, prediction=pred,
            paid=r['paid'], route_work=route['paid'], parents=[o.get('parents', []) for o in ops],
            cause=route.get('reason'))
    C.dump(out/'scores.json', rows)
    for k, group in rows.items():
        print(k, *(f"{a} {group[a]['status']} {group[a]['route_work']}" for a in C.ARMS))


if __name__ == '__main__':
    main()
