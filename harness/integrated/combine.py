"""Attach the supplied fallbacks to a learned agenda without changing its parent."""
import argparse
from pathlib import Path

from run import P


def combine(learned):
    front = learned.value('agenda')
    extra = [r for r in P.seed(full=True).value('agenda') if r not in front]
    for r in front + extra:
        P.validate(r)
    return learned.derive('combined', 'supplied fallback list following learned policy',
                          {'agenda': lambda a: P.expr(a, front + extra)})


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--state', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    args = ap.parse_args()
    if args.out.exists():
        ap.error('choose a new state file')
    child = combine(P.S.load(args.state))
    child.save(args.out)
    print(child.digest)
