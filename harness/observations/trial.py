"""Train once on raw read scopes, freeze, and test two independent counting paths."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import argparse
import json
import random
import secrets
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.framework import trial as source
from harness.framework.projection import CAP, run as baseline
from harness.representations.audit import audit, check
from harness.representations.draw import blocks
import entry
import interfaces
import invention
import observations as O
from observe_search import fit, discover
import partition_search
from psolve.universal_discovery import Exhausted, Meter

# One ungraded binary mission. The proposer receives the compiler's read
# scopes. It is never given a desired program, a peer list or a last-read table.
PRACTICE = [[(0, 1), (1, 3), (2, 4), (3, 5)]]


def task(mission, m):
    a = entry.O.Arena(m)
    q = entry.B.mission_task(a, mission)
    return entry.B.freeze_params(a, q.args[0], a.value(q.args[1]))


def train(cases, mode, active=False):
    m = Meter(CAP)
    schedules = []
    try:
        for edges in cases:
            t = task(source.mission('words', 6, edges), m)
            p = interfaces.Projection(t, CAP-m.paid)
            try:
                p.task = p.arena.unpack(entry.O.Arena(p.m).pack(t))
                p.split(p.domain(), {})
            finally:
                m.pay('training_compile', p.m.paid)
            schedules.append((len(p.coords), [c[0] for c in p.checks]))
        if active:
            check(len(schedules) == 1, 'single probe source')
            rule, log = discover(m, schedules[0], mode)
        else:
            rule, log = fit(m, schedules, mode)
    except Exhausted:
        rule, log = None, dict(mode=mode, reason='budget')
    check(m.paid == sum(m.count.values()) <= CAP, 'training work')
    return dict(rule=rule, search=log, work=m.paid, ledger=dict(m.count))


def check_witness(cases, log):
    a, b = log['witness']
    for key in ('step', 'position', 'frequency'):
        check(a[key] == b[key], 'observations differ')
    check(a['keep'] != b['keep'], 'decisions agree')
    for row in (a, b):
        p = row['position']
        incident = [edge for edge in cases[row['case']] if p in edge]
        check(0 <= p <= row['step'] < 6 and len(incident) == row['frequency'], 'bad frequency')
        # Independently replay an irreversible deletion through the read events.
        for step in range(row['step']+1, 6):
            if any(max(edge) == step for edge in incident):
                check(row['keep'], 'missing future read')
                break
        else:
            check(not row['keep'], 'spurious future read')


def check_probe(cases, log):
    change = log['probe']
    i, before, after = (change[k] for k in ('row', 'before', 'after'))
    rows = [tuple(edge) for edge in cases[0]]
    check(0 <= i < len(rows) and before in rows[i] and after not in rows[i] and
          0 <= after < 6, 'invalid probe')
    rows[i] = tuple(sorted(after if v == before else v for v in rows[i]))
    check(rows == [tuple(edge) for edge in log['changed']], 'wrong intervention')
    check_witness([cases[0], rows], log)


def variation(seed, count=24):
    rng = random.Random(seed)
    edges = list(combinations(range(6), 2))
    stats = Counter()
    for _ in range(count):
        cases = [rng.sample(edges, 4) for _ in range(2)]
        passive = train(cases, 'guided')
        if 'witness' in passive['search']:
            check_witness(cases, passive['search'])
            stats['natural_collisions'] += 1
        one = train(cases[:1], 'plain')
        stats['one_work'] += one['work']
        stats['one_'+stress(one['rule']) if one['rule'] else 'one_no_fit'] += 1
        guided, plain = [train(cases[:1], mode, True) for mode in ('guided', 'plain')]
        for row in (guided, plain):
            mode = row['search']['mode']
            stats[mode+'_work'] += row['work']
            stats[mode+'_comparisons'] += row['search'].get('comparisons', 0)
        if 'witness' not in guided['search']:
            stats[guided['search']['reason']] += 1
            continue
        check_probe(cases, guided['search'])
        check(guided['rule'] == plain['rule'], 'screen removed a fitting rule')
        stats['paired'] += 1
        stats['guided_cheaper'] += int(guided['work'] < plain['work'])
        if guided['rule'] is None:
            stats['no_fit'] += 1
            continue
        # Independent small transfer check, including isolated vertices.
        stats[stress(guided['rule'])] += 1
    return dict(stats)


def stress(rule):
    from own_cases import Unsupported
    pool = [s for k in (1, 2, 3) for s in combinations(range(4), k)]
    extra = False
    for arity in (1, 2):
        for scopes in combinations(pool, arity):
            try:
                plan = O.plan(Meter(CAP), 4, scopes, rule, {})
            except Unsupported:
                return 'unsafe_refused'
            expected = [tuple(i for i in range(k+1) if any(i in s and max(s) > k for s in scopes))
                        for k in range(4)]
            for live, minimum in zip(plan, expected, strict=True):
                check(set(live).issuperset(minimum), 'unsafe plan accepted')
            extra |= plan != expected
    return 'safe_extra' if extra else 'exact'


def targets(seed):
    rng = random.Random(seed)
    for i in range(8):
        n = 9+i
        length = rng.randint(1, n//4)
        mission = blocks(n, length, rng.choice((1, 2)), ('words', 'maps', 'colours')[i%3])
        # Pair and triple factors survive diagonal substitution in the counter.
        limit = 2+i%2
        extra = '+'.join(f'x[(j+{u})%n]' for u in range(limit))
        mission['term'] = mission['term'][:-1]+f' and forall(j,integers(0,n-1),{extra}<{limit}))'
        yield 'local'+str(i), mission
    yield 'necklace', json.loads((ROOT/'harness/invention/missions/16.json').read_text())


def target_reference(label, mission):
    if label == 'necklace':
        from harness.invention.references import necklaces
        return necklaces()
    p = mission['parameters']
    n, b = p['n'], p['b']
    limit = 2+int(label[5:])%2
    total = 0
    for w in product(range(2), repeat=n):
        if (1,)*limit in tuple(zip(*(w[j:]+w[:j] for j in range(limit)))):
            continue
        total += sum(w[j:j+b] == w[j+b:j+2*b] for j in range(0, 3*b, b)) == p['k']
    return total


def quotient(mission, rule):
    m = Meter(CAP)
    lab = invention.Lab(task(mission, Meter(CAP)), m)
    lab.observation = rule
    try:
        answer = partition_search.represent(lab)
    except Exhausted:
        return dict(status='budget', work=m.paid)
    audit(dict(details=lab.detail, operations=lab.events), answer)
    qs = list(lab.detail['quotients'].values())
    if rule:
        check(qs and all(q['observation']['id'] == rule['id'] for q in qs), 'quotient bypass')
        check(any(q['observation']['retained'] for q in qs), 'trivial schedule')
    check(m.paid == sum(m.count.values()) <= CAP, 'quotient work')
    return dict(status='answered', value=answer, work=m.paid, calls=len(qs))


def predict(cases, targets, rule, peer):
    rows = []
    for case in cases:
        mission = source.mission(*case)
        arms = {mode: baseline(mission, mode, prior=peer) for mode in ('direct', 'book', 'transfer')}
        r = interfaces.evaluate(task(mission, Meter(CAP)), CAP, 'forward', observation=rule)
        if r['status'] == 'done':
            check(r['trace']['observation']['id'] == rule['id'], 'fold bypass')
        arms['learned'] = dict(status='answered' if r['status'] == 'done' else r['status'],
                               value=r.get('value'), work=r['work'])
        rows.append(arms)
    second = {label: dict(direct=quotient(m, None), learned=quotient(m, rule)) for label, m in targets}
    return rows, second


def scores(rows, refs):
    out = {}
    for arms, ref in zip(rows, refs, strict=True):
        for name, row in arms.items():
            c = out.setdefault(name, Counter())
            status = row['status']
            if status == 'answered':
                status = 'correct' if type(row['value']) is int and row['value'] == ref else 'wrong'
            c[status] += 1
            c['work'] += row['work']
            c['calls'] += row.get('calls', 1)
    return {name: dict(stats) for name, stats in out.items()}


def store(path, data, verify):
    content = json.dumps(data, indent=2, sort_keys=True)+'\n'
    if verify:
        check(path.read_text() == content, f'replay mismatch {path.name}')
    else:
        with path.open('x') as f:
            f.write(content)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--seed', type=int)
    parser.add_argument('--verify', action='store_true')
    args = parser.parse_args()
    out = args.out
    if args.verify:
        seed = json.loads((out/'run.json').read_text())['seed']
        check(args.seed is None or args.seed == seed, 'wrong replay seed')
    else:
        out.mkdir(exist_ok=False, parents=True)
        seed = args.seed if args.seed is not None else secrets.randbits(32)
    from harness.integrated.run import fingerprint
    meta = dict(runtime=fingerprint(), seed=seed, cap=CAP, state=entry.STATE.load(entry.DEFAULT_STATE).digest,
                harness=O.digest([Path(p).read_text() for p in (__file__, source.__file__,
                                  baseline.__code__.co_filename, blocks.__code__.co_filename,
                                  audit.__code__.co_filename, ROOT/'harness/invention/references.py',
                                  ROOT/'harness/invention/missions/16.json')]))
    store(out/'run.json', meta, args.verify)
    print('seed', seed, flush=True)
    train_results = {k: train(PRACTICE, k, True) for k in ('scalar', 'unfiltered', 'plain', 'guided')}
    train_results['one'] = train(PRACTICE, 'plain')
    guided = train_results['guided']
    check_probe(PRACTICE, guided['search'])
    check(guided['rule'] and guided['rule'] == train_results['plain']['rule'], 'training disagreement')
    store(out/'training.json', train_results, args.verify)
    store(out/'observation.json', guided['rule'], args.verify)
    rule = O.load(out/'observation.json')
    print(rule)
    for k, v in train_results.items():
        log = v['search']
        print(k, v['work'], 'work', log.get('features'), 'features', log.get('comparisons'), 'comparisons')
    peer = baseline(source.mission(*source.PRACTICE), 'relations')
    cases = list(source.draw(seed))
    other = list(targets(seed))
    rows, second = predict(cases, other, rule, peer['rule'])
    store(out/'predictions.json', [rows, second], args.verify)
    # All predictions are fixed before calculating any answer.
    result = dict(folds=scores(rows, map(lambda c: source.reference(*c), cases)),
                  quotients=scores([second[k] for k, _ in other[:-1]],
                                   [target_reference(k, t) for k, t in other[:-1]]),
                  necklace=scores([second['necklace']], [target_reference(*other[-1])]),
                  variation=variation(seed), peer_practice=peer['work'], stress=stress(rule))
    store(out/'summary.json', result, args.verify)
    print(json.dumps(result, sort_keys=True))
    check(all('wrong' not in v for group in ('folds', 'quotients', 'necklace')
              for v in result[group].values()), 'wrong answers')


if __name__ == '__main__':
    main()
