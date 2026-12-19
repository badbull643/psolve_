"""Audit the published result files, state digests, budgets and paired outcomes."""
import json
from pathlib import Path

from run import BUDGET, P, R, fingerprint, frozen_ok
from combine import combine

HERE = Path(__file__).parent / 'results'

# The published records always belong to the original freeze. Pin the
# default-policy release separately so any other runtime drift still fails.
FROZEN = 'f61dee9a63ff55dd059269c0c0d8154dfa297c6545007e921fcf4345180db4f5'
COMBINED_DEFAULT = '0dd9555395b0eef2740b5cde1a384ff9e83c1f260b94e97e6cec5e8608ce6e76'

INVENTION = '7b41a1bfd9f37c44db999277229a708f2e0d74474e7fc22a59ea6055eac2e10a'

OBSERVATIONS = '4899294d14b6c4ec0e158218802f44790cc98b4a4beccf7d6c178384a21df99f'
PARTITIONS = 'e42b60d9e96a8a96618afc70ad66028459d27eaf04708b775d5f94afd44a01cc'
SCREENED = '185ed2092221f6d5bb903455c6daf049e60901e87a0830171fc8e0ef3fd7b117'
MASKS = '04e637280eabe937a2b79130f47fdc361744447c09472a72a00e93b34f3bad5a'


def load(path):
    return json.loads(path.read_text())


def check(condition, reason):
    if not condition:
        raise ValueError(str(reason))


def audit():
    runtime = fingerprint()
    check(runtime in (FROZEN, COMBINED_DEFAULT, INVENTION, MASKS, SCREENED, PARTITIONS, OBSERVATIONS), 'unexpected runtime fingerprint')
    if runtime != FROZEN:
        print('Checking historical experiment records against their original freeze.')
    ok, protocol = frozen_ok()
    check(ok, 'wrong generator')
    for label in ('adaptive', 'fixed'):
        base = HERE / label
        report = load(base / 'run.json')
        check(report['code'] == FROZEN and report['protocol'] == protocol, 'code mismatch')
        check(report['fixed_controller'] == (label == 'fixed'), 'controller')
        check(report['budget'] == BUDGET and report['rounds'] == 4, 'protocol')
        check(report['seed'] == P.seed().digest, 'seed')
        current = report['seed']
        cases = [(f'gen{i}', r) for i, r in enumerate(report['generations'])]
        cases += [('seed_final', report['paired_seed']), ('supplied_final', report['paired_supplied'])]
        for name, stats in cases:
            path = base / (name + '.json')
            batches = load(path)
            check([len(b) for b in batches] == [20, 20, 5], path)
            check(stats['train'] == R.score(batches[0] + batches[1]), path)
            check(stats['held'] == R.score(batches[2]), path)
            check(all(0 <= r['paid'] <= BUDGET for b in batches for r in b), path)
            if label == 'fixed':
                check(batches == load(HERE / 'adaptive' / path.name), 'controller arms diverged')
        for i, generation in enumerate(report['generations']):
            st = P.S.load(base / f'state{i}.json')
            check(st.digest == current == generation['state'], i)
            if i == report['rounds']:
                break
            edit = load(base / f'edit{i}.json')
            check(edit['parent'] == current, i)
            if edit['adopted'] is not None:
                t = edit['trials'][edit['adopted']]
                check(R.safe(t['fit']) and R.safe(t['validation']), 'admission')
                child = P.S.load(base / f'state{i+1}.json')
                check(child.parent == current and child.value('agenda') == t['agenda'], i)
            current = edit['child']
        check(report['paired_seed']['state'] == report['seed'], label)
        check(report['paired_supplied']['state'] == P.seed(True).digest, label)
        print(label, 'verified', current[:12])
    data = load(HERE / 'confirm.json')
    check(data['states']['learned'] == current and data['code'] == FROZEN, 'confirmation')
    combined = P.S.load(HERE / 'combined.json')
    check(combine(st).digest == combined.digest, 'combined state')
    extra = load(HERE / 'combined_confirm.json')
    check(extra['state'] == combined.digest and extra['salt'] == data['salt'], 'fallback policy')
    check(len(data['draws']) == len(extra['draws']) == 5, 'confirmation length')
    for key in ('seed', 'learned', 'supplied', 'combined'):
        all_rows = []
        for i, draw in enumerate(data['draws']):
            group = extra['draws'][i] if key == 'combined' else draw[key]
            rows = [dict(status=s, paid=p) for s, p, _ in group['rows']]
            check(len(rows) == 45 and all(0 <= r['paid'] <= BUDGET for r in rows), i)
            check(R.score(rows[:40]) == group['train'] and R.score(rows[40:]) == group['held'], key)
            all_rows.extend(rows)
        print(key, R.score(all_rows))


if __name__ == '__main__':
    audit()
