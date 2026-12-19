"""Paired exposure audit. Print aggregate results and the reproducible draw seed."""
from collections import Counter
from itertools import product
from pathlib import Path
import argparse
import random
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.framework.projection import run, MODES, CAP
import entry
import improve
import reflection


def mission(family, n, scopes):
    domain = {
        'words': f'sequences(integers(0,1),{n})',
        'maps': f'functions(integers(0,{n-1}),integers(0,1))',
        'sets': f'subsets(integers(0,{n-1}))',
        'colours': f'colourings(integers(0,{n-1}),3)',
    }[family]

    def clause(scope):
        if family == 'sets':
            return 'not ('+' and '.join(f'member({j},x)' for j in scope)+')'
        if family == 'colours':
            a, b = scope
            return f'x[{a}]!=x[{b}]'
        return '+'.join(f'x[{j}]' for j in scope)+'<'+str(len(scope))

    predicate = ' and '.join('('+clause(s)+')' for s in scopes)
    return dict(schema='psolver-v185', kind='evaluate', parameters={},
                term=f'count(x,{domain},{predicate})')


PRACTICE = ('words', 8, [(0, 1), (1, 3), (3, 4), (4, 7), (2, 5), (6, 7)])


def draw(seed):
    rng = random.Random(seed)
    for family in ('words', 'maps', 'sets', 'colours'):
        for t in range(5):
            n = 8+t if family == 'colours' else 11+2*t
            width = 2+t%3
            arity = 3 if family == 'maps' else 2
            scopes = []
            for i in range(n-arity+1):
                others = rng.sample(range(i+1, min(i+1+width, n)), arity-1)
                scopes.append((i, *sorted(others)))
            yield family, n, scopes


def reference(family, n, scopes):
    # Direct enumeration over original objects, with no solver calls.
    if family == 'colours':
        return sum(all(x[a] != x[b] for a, b in scopes) for x in product(range(3), repeat=n))
    masks = [sum(1 << j for j in scope) for scope in scopes]
    return sum(all(x & mask != mask for mask in masks) for x in range(1 << n))


def inventory():
    st = entry.STATE.load(entry.DEFAULT_STATE)
    edits = improve.neighbours(st)
    print('state', st.digest, len(st.entries), 'entries')
    print('one-edit neighbours', len(edits), 'targets', sorted({k for _, e in edits for k in e}))
    print('procedure forms', len(list(reflection.procedures())))
    print('controller proposals including incumbent', len(list(reflection.controllers(st, True))))
    print('projection book', st.value('projection_book'))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--seed', type=int, required=True)
    args = parser.parse_args()
    inventory()
    print('seed', args.seed, 'cap', CAP)
    train = run(mission(*PRACTICE), 'relations')
    tasks = list(draw(args.seed))
    rows = []
    for case in tasks:
        problem = mission(*case)
        rows.append({m: run(problem, m, train['rule'] if m == 'transfer' else None) for m in MODES})

    # Keep grades out of both selection and prediction.
    if train['value'] != reference(*PRACTICE):
        raise RuntimeError('practice failed')
    print('practice rule', train['rule'], 'work', train['work'])
    refs = [reference(*case) for case in tasks]
    wrong = 0
    for mode in MODES:
        totals = Counter()
        rules = Counter()
        families = Counter()
        for (family, _, _), group, ref in zip(tasks, rows, refs, strict=True):
            row = group[mode]
            status = row['status']
            if status == 'answered':
                status = 'correct' if type(row['value']) is int and row['value'] == ref else 'wrong'
                families[family] += int(status == 'correct')
            totals[status] += 1
            totals['work'] += row['work']
            if row['rule']:
                rules[tuple(row['rule'])] += 1
        wrong += totals['wrong']
        print(mode, dict(totals), 'correct by family', dict(families), 'rules', dict(rules))
    if wrong:
        raise RuntimeError('incorrect predictions')


if __name__ == '__main__':
    main()
