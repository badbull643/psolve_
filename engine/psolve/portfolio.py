"""V175/V197 validation-scored structural candidate portfolios.
Only live checked invocation IDs are validation evidence; the primary
worker has no external training/validation tasks, labels or oracle.
"""
from itertools import combinations
def subsets(defs,capacity):
    return [ix for n in range(min(len(defs),capacity)+1) for ix in combinations(range(len(defs)),n)]

def select_portfolio(candidates,validation_hits):
    """Reuse actual V132 subset enumerator, rank exact validation matches.
    No theorem claim from sampled replay; empty portfolio is meaningful.
    Cost ranking policy itself remains supplied."""
    rows=[]
    for ix in subsets(candidates,min(4,len(candidates))):
        hit=set().union(*(validation_hits[j] for j in ix))
        rank=(-len(hit),len(ix),sum(len(candidates[j]['scheme']['nodes']) for j in ix),ix)
        rows.append((rank,ix,sorted(hit)))
    rows.sort();rank,ix,hit=rows[0]
    return [candidates[i] for i in ix],dict(trials=len(rows),covered=len(hit),selected=list(ix),hits=hit,rows=[dict(indices=list(i),hits=h) for _,i,h in rows])
