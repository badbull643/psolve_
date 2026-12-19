"""Small, stand-alone CP70 runner; does not consume oracle answers."""
import argparse
import json
from pathlib import Path

from psolve import hypersection_discovery as H, base_objects as O
from psolve import universal_discovery as U, scoped_proof as C

HERE = Path(__file__).resolve().parent
DEMO = 'exists(x,integers(0,100),exists(y,integers(0,100),(x+y==53) and (2*x+3*y==142)))'

def main():
    p = argparse.ArgumentParser(description=__doc__)
    inp = p.add_mutually_exclusive_group()
    inp.add_argument('--mission', type=Path, help='Path to a v185 evaluate mission JSON')
    inp.add_argument('--term', help='Nested integer existential/conjunction expression')
    p.add_argument('--budget', type=int, default=120000)
    p.add_argument('--book', type=Path, default=HERE/'learned_book.json')
    p.add_argument('--seed-only', action='store_true', help='Use CP69 prior, no CP70 section/projector training')
    p.add_argument('--output', type=Path, help='Save full result, including trace and proof')
    p.add_argument('--save-book', type=Path, help='Save resulting learned book for subsequent tasks')
    ns = p.parse_args()
    if ns.budget <= 0:
        p.error('budget must be positive')
    mission = json.loads(ns.mission.read_text()) if ns.mission else dict(schema='psolver-v185', kind='evaluate', parameters={}, term=ns.term or DEMO)
    book = H.Book(json.loads((HERE/'seed_prior.json').read_text())) if ns.seed_only else H.import_book(json.loads(ns.book.read_text()))
    result = H.run(mission, book, ns.budget, 'handoff')
    summary = {k: result[k] for k in ('status','paid','new_sections','new_crosses')}
    if result['status'] == 'certified':
        a = O.Arena(U.Meter(2000000))
        summary['proof_replayed'] = bool(C.replay(a, a.m, a.unpack(result['task']), a.unpack(result['proof'])))
        summary['witness'] = result['winner']['values']
        summary['inherited_sections'] = result['winner']['inherited_sections']
        summary['inherited_crosses'] = result['winner']['inherited_crosses']
        if not summary['proof_replayed']:
            raise RuntimeError('root certificate failed replay')
    if 'reason' in result:
        summary['reason'] = result['reason']
    if ns.output:
        ns.output.write_text(json.dumps(result, indent=2)+'\n')
    if ns.save_book:
        ns.save_book.write_text(json.dumps(book.snapshot(), indent=2)+'\n')
    print(json.dumps(summary, indent=2))

if __name__ == '__main__':
    main()
