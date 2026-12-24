"""Does the engine learn methods that help on problems it never saw? See PROTOCOL_METHODS.md.

Problems: miniF2F (harness/outside/minif2f.json, translated by harness/outside/minif2f.py): its valid split is used
for learning and its test split only for the final test. Claims from the earlier benchmarks' families are added:
some for learning, some for validation, fresh ones for the test.

Arms, each a tactic program (engine/tactics.py), all tested on the same test problems:

  default   the hand-written prover as a program (the control)
  hand      the default with the pool moves added as I would add them by hand, written before the seed was drawn
  learned   learned from default by engine/learn.py (level 1), with the base proposer
  meta      the proposer first improved by engine/learn.py (level 2), then learning as in `learned`, same seed
  ablated   learned from default with two of its moves removed (residue splits for there-exists goals, and
            substitution by an equation hypothesis), to see whether learning recovers or replaces them

    python3 harness/bench/methods.py --seed SEED --out harness/bench/methods.json
"""
import argparse
import copy
from hashlib import sha256
import json
from pathlib import Path
import random
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT/'engine'))
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT/'harness'/'bench'))
import learn as L                                        # noqa: E402
import tactics as T                                      # noqa: E402
import repair                                            # noqa: E402
import transfer                                          # noqa: E402
from boundary import steps as K                          # noqa: E402

BUDGET, SECONDS = 50_000, 3.0
ROUNDS = 40
META = dict(variants=4, rounds=12)
FILES = ('harness/bench/PROTOCOL_METHODS.md', 'harness/bench/methods.py', 'harness/outside/minif2f.json',
         'engine/learn.py', 'engine/tactics.py', 'engine/prover.py', 'engine/stepwrite.py', 'engine/steplang.py',
         'boundary/steps.py')


def fingerprint():
    return sha256(b''.join((ROOT/p).read_bytes() for p in FILES)).hexdigest()


def hand():
    """The pool moves placed as I would place them, before any run on the test problems."""
    p = copy.deepcopy(T.DEFAULT)
    p['pre'].insert(0, {'move': 'contradiction'})
    p['pre'].insert(1, {'move': 'residues', 'params': {'moduli': [2, 3, 4], 'over': 'hyps'}, 'when': {'closed': True}})
    p['or'].insert(0, {'move': 'decide'})
    for k in ('ge', 'eq', 'ne'):
        p[k].insert(0, {'move': 'enumerate'})
    p['or'].insert(1, {'move': 'enumerate'})
    return T.check(p)


def ablated():
    p = copy.deepcopy(T.DEFAULT)
    p['exists'] = [m for m in p['exists'] if m['move'] != 'residues']
    p['pre'] = [m for m in p['pre'] if m['move'] != 'substitute_eq']
    return T.check(p)


def check(term, proof):
    return K.check(dict(term=term, parameters={}), proof)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seed', type=int, required=True)
    ap.add_argument('--out', required=True)
    ap.add_argument('--quick', action='store_true', help='a smoke run with 2 rounds (not a result)')
    a = ap.parse_args()
    global ROUNDS, META
    if a.quick:
        ROUNDS, META = 2, dict(variants=1, rounds=1)
    rng = random.Random(a.seed)
    outside = json.loads((ROOT/'harness'/'outside'/'minif2f.json').read_text())['problems']
    seen = set()
    fam = [dict(t, name=t['family']) for t in repair.draw(rng, False, 2, seen)]
    fam += [dict(t, name=t['family']) for t in transfer.draw(rng, 2)]
    for t in fam:
        seen.add(t['term'])
    rng.shuffle(fam)
    valid, fam_train = fam[:len(fam)//2], fam[len(fam)//2:]
    train = [p for p in outside if p['split'] == 'valid']+fam_train
    test_out = [p for p in outside if p['split'] == 'test']
    test_fam = [dict(t, name=t['family']) for t in repair.draw(rng, False, 2, seen) if t['term'] not in seen]
    test_fam += [dict(t, name=t['family']) for t in transfer.draw(random.Random(a.seed+1), 2) if t['term'] not in seen]
    s1, s2, s3 = rng.randrange(10**9), rng.randrange(10**9), rng.randrange(10**9)
    out = dict(seed=a.seed, freeze=fingerprint(), budget=BUDGET, seconds=SECONDS, rounds=ROUNDS, meta=META,
               sizes=dict(train=len(train), valid=len(valid), test_outside=len(test_out), test_families=len(test_fam)),
               arms={})
    progs = dict(default=T.DEFAULT, hand=hand())
    t0 = time.time()
    r = L.learn(T.DEFAULT, train, valid, check, ROUNDS, L.PROPOSER, s1, BUDGET, SECONDS, log=print)
    progs['learned'] = r['program']
    out['learned'] = dict(history=r['history'], cost=r['cost'], seconds=round(time.time()-t0))
    t0 = time.time()
    m = L.improve_proposer(T.DEFAULT, train, valid, check, META['variants'], META['rounds'], (s2, s3), L.PROPOSER,
                           BUDGET, SECONDS, log=print)
    r2 = L.learn(T.DEFAULT, train, valid, check, ROUNDS, m['proposer'], s1, BUDGET, SECONDS, log=print)
    progs['meta'] = r2['program']
    out['meta_level'] = dict(proposer=m['proposer'], history=m['history'], proposer_work=m['work'],
                             learn_history=r2['history'], cost=r2['cost'], seconds=round(time.time()-t0))
    t0 = time.time()
    r3 = L.learn(ablated(), train, valid, check, ROUNDS, L.PROPOSER, s1, BUDGET, SECONDS, log=print)
    progs['ablated'] = r3['program']
    out['ablated'] = dict(start=ablated(), history=r3['history'], cost=r3['cost'], seconds=round(time.time()-t0))
    for name, prog in progs.items():
        res = {}
        for part, probs in (('outside', test_out), ('families', test_fam), ('train', train), ('valid', valid)):
            e = L.evaluate(prog, probs, check, BUDGET, SECONDS)
            res[part] = dict(solved=e['solved'], of=len(probs), work=e['work'], rejected=e['rejected'], wrong=e['wrong'],
                             rows=[dict(name=x['name'], verified=x['verified'], work=x['work']) for x in e['rows']])
        out['arms'][name] = dict(program=prog, **res)
        print(name, {k: (v['solved'], v['of']) for k, v in res.items()}, flush=True)
    Path(a.out).write_text(json.dumps(out, indent=1, default=str))


if __name__ == '__main__':
    main()
