"""Exploratory follow-up to comparison 14, written after reading its result: is the recovered gcd test held back by
the cost of evaluating it? Same test claims; programs evaluated with and without stopping folds early.

    python3 harness/claims/followup14.py scratch/fourteenth.json harness/claims/results/fourteenth_followup.json
"""
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import compare14                                        # noqa: E402
import elementary as el                                 # noqa: E402
import recover as rc                                    # noqa: E402
from compare import summary                             # noqa: E402


def tup(x):
    return tuple(tup(y) if isinstance(y, list) else y for y in x) if isinstance(x, list) else x


def arm(args):
    name, slot, prog, short, flat, tests = args
    sub = rc.ProgramTest(prog, short=short)
    if flat:
        sub.STEP = 10**9                        # charge 1 per use: the cost of the engine's own copy is not charged
    rows = compare14.run_claims(slot, sub, tests)
    return dict(arm=name, slot=slot, **summary(rows), uses=sub.uses, stopped=sub.stopped)


def main():
    d = json.loads(Path(sys.argv[1]).read_text())
    tests = d['tests']
    found = [r for r in d['recovered'] if r['slot'] == 'gcd' and r['method'] == 'levels + made' and r['program']]
    jobs = []
    for r in found:
        prog = tup(r['program'])
        jobs += [(f"recovered #{r['seed']}, stopping early", 'gcd', prog, True, False, tests),
                 (f"recovered #{r['seed']}, no evaluation charge", 'gcd', prog, True, True, tests)]
    jobs += [('termwise as written (el.TERMWISE)', 'termwise', el.TERMWISE, False, False, tests)]
    with ProcessPoolExecutor(2) as pool:
        out = list(pool.map(arm, jobs))
    for a in out:
        print(f"{a['arm']:<48} proved {a['verified']} rejected {a['rejected']} work {a['work']}")
    Path(sys.argv[2]).write_text(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
