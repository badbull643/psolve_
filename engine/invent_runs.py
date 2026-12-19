"""Repair a nonlocal sum by synthesizing the effect of a whole run."""
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import comb, prod

from invention import need
from invent_sum import fit, fitted, recall


def run_operator(lab):
    # A single element debits the residual. Infer a closed batching operation
    # via failed base and induction obligations. The accepted tree is needed
    # even when a run only contributes a single element.
    names = ['remaining', 'value', 'copies']
    failures = []
    def generate():
        warm = any(p.get('goal') == 'run debit' for p in lab.prior)
        if not warm:
            yield lab.var(names[0])
        for degree in range(1, 4):
            terms = [indices for k in range(degree+1)
                     for indices in combinations_with_replacement(range(len(names)), k)]
            def feature(z):
                return [prod(z[j] for j in indices) for indices in terms]
            factors = []
            for indices in terms:
                factor = None
                for j in indices:
                    x = lab.var(names[j])
                    factor = x if factor is None else lab.t('mul', factor, x)
                factors.append(factor if factor is not None else lab.const(1))
            yield from recall(lab, 'run debit', factors)
            if warm and degree < 3:
                continue
            while True:
                rows = []
                for r, v, c in failures:
                    row = feature([r, v, c])
                    if c:
                        row = [a-b for a, b in zip(row, feature([r, v, c-1]))]
                    rows.append((row, -v if c else r))
                co = fit(lab.m, rows, len(terms))
                if co is None:
                    break
                yield fitted(lab, factors, co)
    def verify(tree):
        return lab.feedback(failures, 4**3, violations(tree))

    def violations(tree):
        for r, v in product(range(4), repeat=2):
            prev = None
            for c in range(4):
                actual = lab.apply(tree, remaining=r, value=v, copies=c)
                required = r if c == 0 else prev - v
                if actual != required:
                    error = dict(residual=r, symbol=v, multiplicity=c,
                                 actual=str(actual), required=str(required))
                    yield (r, v, c), (r*4+v)*4+c+1, error
                prev = actual
    return lab.discover('run debit', dict(obstruction='nonlocal total', step='subtract one symbol'),
                        generate(), verify, 'Degree at most three in each argument. Base and successor '
                        'identities hold on a spanning grid (the difference has lower degree in copies).',
                        adaptive=True)


def repair_runs(lab):
    task = lab.task
    need(task.op == 'term/count' and task.args[1].op == 'term/dom_sequences', 'no sequence count')
    seq, dom, cond = task.args
    alphabet, size = dom.args
    n = lab.apply(size)
    need(type(n) is int and 1 <= n <= 128 and alphabet.op == 'term/dom_integers'
         and cond.op == 'term/and', 'requires a bounded alphabet')
    lo, hi = [lab.apply(c) for c in alphabet.args]
    need(type(lo) is type(hi) is int and 0 <= hi-lo <= 300, 'alphabet width')
    eq, constraint = cond.args
    need(eq.op == 'term/eq' and eq.args[0].op == 'term/total'
         and constraint.op == 'term/forall', 'no separable total')
    total, value = eq.args
    target = lab.apply(value)
    i, domain, body, guard = total.args
    index = lambda v: lab.t('index', seq, v)
    def covers(d, a, b):
        return d.op == 'term/dom_integers' and all(type(lab.apply(t)) is int and lab.apply(t) == x
                                                  for t,x in zip(d.args,(a,b)))
    need(type(target) is int and i is not seq and covers(domain,0,n-1)
         and body is index(i) and guard is lab.const(True), 'sum is not over all positions')
    j, interval, relation = constraint.args
    need(j is not seq and relation.op == 'term/le', 'not a run constraint')
    lhs, rhs = relation.args
    if rhs.op == 'term/sub':
        gap = lab.apply(lhs)
        need(type(gap) is int and gap > 0 and covers(interval,1,n-1) and
             rhs is lab.t('sub', index(j), index(lab.t('sub', j, lab.const(1)))), 'not ordered by gap')
        labeled = False
    else:
        need(rhs.op == 'term/count' and lhs is j and covers(interval,lo,hi), 'not a prefix threshold')
        k, positions, pred = rhs.args
        need(k not in (j, seq) and covers(positions,0,n-1) and
             pred is lab.t('le', index(k), j), 'not exchangeable')
        gap, labeled = 1, True

    debit = run_operator(lab)
    @lru_cache(None)
    def count(v, left, r):
        lab.m.pay('cell', 4)
        if v > hi:
            return int(left == 0 and r == 0)
        spacing = 0 if labeled else gap*left*(left-1)//2
        if r < v*left+spacing or r > hi*left-spacing:
            return 0
        result = 0
        for c in range((left if labeled else min(left,1))+1):
            lab.m.pay('transition', 3)
            if labeled and n-left+c < v:
                continue
            weight = comb(left, c) if labeled else 1
            if labeled:
                lab.m.pay('choose', min(c, left-c)+1)
            result += weight * count(v+(gap if c else 1), left-c,
                                     lab.apply(debit, remaining=r, value=v, copies=c))
        return result

    answer = count(lo, n, target)
    lab.detail.update(cells=count.cache_info().currsize, labelled=labeled)
    return answer
