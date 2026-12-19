"""Sanity-check encodings at tiny sizes with V114's plain evaluator (no solver stages)."""
import sys, json
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parent))
from psolve.spec import Spec
from psolve.evaluate import answer, shutdown
import answers as R
from itertools import product, permutations, combinations
from math import comb
small = {
 'A01': ({'n':10,'gap':2}, R.a01(10)),
 'A02': ({'n':6}, R.a02(6)),
 'A03': ({'n':4}, R.a03(4)),
 'A04': ({'c':41}, 40),
 'A05': ({'N':2024}, 4320),
 'A06': ({'N':1000,'p':2,'q':3,'r':5}, 266),
 'A07': ({'n':10}, R.a07(10)),
 'A08': ({'k':6}, 12),
 'A09': ({'s':7,'m':4}, sum(1 for a in range(1,5) for b in range(1,5) for c in range(1,5) if a+b+c==7)),
 'A10': ({'n':9,'k':3}, comb(7,3)),
 'A11': ({'c':100,'e':10}, 890),
 'A12': ({'N':20,'m':5}, 8),
 'A13': ({'n':4}, 10),
 'A14': ({'n':5,'k':3}, 30),
 'A15': ({'lo':1}, 24),
 'A16': ({'n':8,'m':3}, R.a16(8)),
}
if __name__ == '__main__':
    bad = 0
    for pid, (P, ref) in small.items():
        s = Spec(str(__import__('pathlib').Path(__file__).resolve().parent/f'enc_v114/{pid}.py'))
        r = answer(s, P, 20.0)
        v = r.get('value')
        try: v = int(v)
        except Exception: pass
        ok = r['status'] == 'done' and v == ref
        bad += not ok
        print(pid, P, 'kind', s.kind, '->', r['status'], v, 'ref', ref, 'OK' if ok else '<<<')
    shutdown()
    print('mismatches', bad)
