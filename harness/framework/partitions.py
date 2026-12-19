"""Separate availability of joined partitions from the strategy for selecting them."""
from collections import Counter
from pathlib import Path
from unittest.mock import patch
import argparse
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.framework.projection import CAP
from harness.representations.draw import generate
from harness.representations.audit import audit
import entry
import invention
import partition_search as search
from psolve.universal_discovery import Exhausted, Meter

CONDITIONS = ('average', 'single', 'search', 'all')


def predict(mission, mode):
    if mode not in CONDITIONS:
        raise ValueError(mode)
    a = entry.O.Arena(Meter(CAP))
    q = entry.B.mission_task(a, mission)
    task = entry.B.freeze_params(a, q.args[0], a.value(q.args[1]))
    m = Meter(CAP)
    lab = invention.Lab(task, m)
    lab.representation = 'single' if mode == 'all' else mode
    original = search.synthesize

    def intervene(lab, space, group, strict, filters, method):
        if mode == 'all':
            # The keys are the actual partitions. Recipe length determines
            # eligibility in single mode. Keep the same keys, order and
            # equations, admitting every column to the initial fit.
            space = {p: (p,) if recipe else () for p, recipe in space.items()}
        return original(lab, space, group, strict, filters, method)

    answer = None
    try:
        with patch.object(search, 'synthesize', intervene):
            answer = search.represent(lab)
    except Exhausted:
        status = 'budget'
    except invention.Refusal:
        status = 'refused'
    else:
        status = 'answered'
        audit(dict(details=lab.detail, operations=lab.events), answer)
    if not 0 <= m.paid == sum(m.count.values()) <= CAP:
        raise RuntimeError('work accounting')
    info = lab.detail.get('partition_system', {})
    if mode == 'all' and info and len(info['primary']) != info['distinct']:
        raise RuntimeError('not all distinct columns were eligible')
    return dict(status=status, answer=answer, work=m.paid, rows=info.get('equations'),
                joins=len(info.get('extensions', [])), counts=len(lab.detail.get('quotients', {})))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--salt', required=True)
    args = parser.parse_args()
    tasks = dict(generate(args.salt))
    tasks['necklace'] = json.loads((ROOT/'harness/invention/missions/16.json').read_text())
    results = {}
    for label, mission in tasks.items():
        rows = {mode: predict(mission, mode) for mode in CONDITIONS}
        equations = [r['rows'] for r in rows.values() if r['rows'] is not None]
        if not equations or any(rows != equations[0] for rows in equations):
            raise RuntimeError('incomparable systems')
        results[label] = rows

    from harness.representations.reference import reference
    from harness.invention.references import necklaces
    refs = {k: necklaces() if k == 'necklace' else reference(k, m) for k, m in tasks.items()}
    wrong = 0
    for mode in CONDITIONS:
        totals = Counter()
        for k, rows in results.items():
            r = rows[mode]
            status = r['status']
            if status == 'answered':
                status = 'correct' if type(r['answer']) is int and r['answer'] == refs[k] else 'wrong'
            if k == 'necklace':
                print('necklace', mode, status, r['work'])
            else:
                totals[status] += 1
                totals.update(work=r['work'], counts=r['counts'], used_extensions=int(bool(r['joins'])))
            wrong += int(status == 'wrong')
        print('generated', mode, dict(totals))
    if wrong:
        raise RuntimeError('incorrect predictions')


if __name__ == '__main__':
    main()
