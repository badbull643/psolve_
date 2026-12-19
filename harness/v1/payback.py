"""Audit saved long runs and compute cumulative break-even points from actual bills."""
from collections import Counter
from pathlib import Path
import argparse
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.v1 import streams as S


def compare(rows, baseline):
    """Positive is cheaper. A tie does not establish a lead."""
    solving = research = 0
    first = since = None
    comparable = True
    curve = []
    for i, (r, b) in enumerate(zip(rows, baseline, strict=True), 1):
        S.check(r['task'] == b['task'], 'unpaired missions')
        comparable &= (r['status'] == b['status'] == 'solved' and not r['rejected'] and not b['rejected'])
        solving += b['solve']-r['solve']
        research += r['research']['work']-b['research']['work']
        gain = solving-research
        curve.append(gain)
        if comparable and gain > 0:
            first = first or i
            since = since or i
        else:
            since = None
    return dict(solving_saved=solving, additional_research=research, net=solving-research,
                comparable=comparable, first=first if comparable else None,
                ahead_through_end=since, curve=curve)


def describe(rows):
    counts = Counter()
    for r in rows:
        s = r['research']
        e = s.get('value', {})
        c = s.get('controller', {})
        counts.update(jobs=1, solved=int(r['status'] == 'solved'), rejected=int(r['rejected']),
                      paid=r['paid'], solving=r['solve'], research=s['work'],
                      measurement=e.get('measurement', 0), comparisons=int('opened' in e),
                      probes=int('probe' in e), paused=int(e.get('status') == 'paused'),
                      accepted=int(s['decision'] == 'adopt'), budget=int(s['decision'] == 'budget'),
                      attempts=int('source' in s), generator_changes=int('adopted_program' in s),
                      rule_changes=int('adopted_policy' in s), corrections=int('value_loss' in s),
                      forecast_changes=int('unadjusted' in c and c['unadjusted'] != s['plan']['action']),
                      uses=sum(bool(op.get('policy')) for op in r['operations']))
    return dict(counts)


def methods(rows):
    by_goal = {}
    for r in rows:
        for op in r['operations']:
            counts = by_goal.setdefault(op['goal'], Counter())
            counts.update(operations=1, tested=op.get('tested', 0), work=op.get('work', 0),
                          reused=int(bool(op.get('reused'))), composed=int(bool(op.get('parents'))))
    return by_goal


def report(out, seed, stream):
    cases = S.workload(seed, stream)
    data = {}
    for mode in S.MODES:
        d = json.loads((out/f'{stream}-{mode}.json').read_text())
        S.validate(d, cases, mode)
        data[mode] = d
    rows = {k: v['rows'] for k, v in data.items()}
    for mode in S.RESTART:
        S.check(rows[mode][:S.V.BLOCK] == rows['value'][:S.V.BLOCK], 'different training')
    result = {}
    for mode, jobs in rows.items():
        inv = data[mode]['status']['inventory']
        against = {name: compare(jobs, rows[name]) for name in ('frozen', 'memory', 'controller',
                                                                  'value', 'ignore', 'reuse')}
        result[mode] = dict(total=describe(jobs), methods=methods(jobs), after=describe(jobs[S.V.BLOCK:]),
                            controller_generation=(inv['controller'] or {}).get('generation', 0),
                            blocks=[describe(jobs[i:i+S.V.BLOCK]) for i in range(0, len(jobs), S.V.BLOCK)],
                            against=against)
    return result


def chart(out, seed, studies):
    """Only numeric bills and answer counts enter the offline chart."""
    runs = {}
    for stream, study in studies.items():
        runs[stream] = {}
        for mode, summary in study.items():
            jobs = json.loads((out/f'{stream}-{mode}.json').read_text())['rows']
            clean = all(r['status'] == 'solved' and not r['rejected'] for r in jobs)
            runs[stream][mode] = dict(solve=[int(r['solve']) for r in jobs],
                                      study=[int(r['research']['work']) for r in jobs],
                                      solved=summary['total']['solved'], clean=clean)
    data = json.dumps(dict(seed=int(seed), jobs=S.JOBS, runs=runs), separators=(',', ':'))
    template = Path(__file__).with_suffix('.html').read_text()
    return template.replace('/*PAYBACK_DATA*/null', data)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--verify', action='store_true')
    args = p.parse_args()
    out = args.out
    run = json.loads((out/'run.json').read_text())
    S.check(run['engine'] == S.V.fingerprint() and run['jobs'] == S.JOBS and
            run['block'] == S.V.BLOCK and run['horizon'] == S.HORIZON, 'run configuration changed')
    studies = {}
    for stream in S.STREAMS:
        study = studies[stream] = report(out, run['seed'], stream)
        S.store(out/f'{stream}-payback.json', study, args.verify)
        print(stream, 'mode solved work research measurement vs_controller first ahead_through_end')
        for mode, entry in study.items():
            c = entry['total']
            diff = entry['against']['controller']
            print(mode, c['solved'], c['paid'], c['research'], c['measurement'], diff['net'],
                  diff['first'], diff['ahead_through_end'], flush=True)

    path = out/'PSolver-payback.html'
    content = chart(out, run['seed'], studies)
    if args.verify:
        S.check(path.read_text() == content, 'chart mismatch')
    else:
        with path.open('x') as file:
            file.write(content)


if __name__ == '__main__':
    main()
