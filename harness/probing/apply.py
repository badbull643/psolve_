"""Use a saved probing policy to learn an observation on a new finite fold."""
from pathlib import Path
import argparse
import json
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from harness.probing import controller as C
from harness.observations.trial import task, interfaces
from psolve.universal_discovery import Exhausted
from own_cases import Unsupported


def learn_observation(mission, policy):
    m = C.Meter(C.CAP)
    t = task(mission, m)
    projection = interfaces.Projection(t, C.CAP-m.paid)
    projection.task = projection.arena.unpack(C.O.Arena(projection.m).pack(t))
    projection.split(projection.domain(), {})
    m.pay('compile', projection.m.paid)
    n = len(projection.coords)
    scopes = tuple(row[0] for row in projection.checks if row[0])
    if not scopes:
        raise Unsupported('no read patterns to study')
    episode = C.Episode(n, scopes)
    result = episode.apply(policy)
    m.pay('learner', result['work'])
    if result['rule'] is None:
        raise Unsupported('no new observation verified')
    C.O.plan(m, n, scopes, result['rule'], {})
    return result['rule'], dict(work=m.paid, probes=result['probes'], refit=result['refit'])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mission', type=Path)
    parser.add_argument('--policy', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    try:
        p = C.load(args.policy)
        rule, summary = learn_observation(json.loads(args.mission.read_text()), p)
        with args.out.open('x') as f:
            json.dump(rule, f, indent=2)
            f.write('\n')
    except Exhausted:
        parser.error('learning budget exhausted')
    except (Unsupported, OSError, ValueError) as e:
        parser.error(str(e))
    print(json.dumps(summary))


if __name__ == '__main__':
    main()
