"""Replace repeated inverse queries by a forward scan with a synthesized cutoff."""
from collections import Counter
from heapq import heappop, heappush
from itertools import count, product

from invention import need
from invent_sum import fitted, recall


def coefficients(lab, t, obj, dimensions):
    """Exact multivariate polynomial in coordinate slots, represented sparsely."""
    lab.m.pay('polynomial')
    if t.op == 'term/const' and type(t.args[0].atom) is int:
        return {(): t.args[0].atom}
    if t.op == 'term/index' and t.args[0] is obj:
        j = lab.apply(t.args[1])
        need(type(j) is int and 0 <= j < dimensions, 'not a coordinate')
        return {(j,): 1}
    need(t.op in ('term/add', 'term/sub', 'term/mul'), 'nonpolynomial value')
    a, b = [coefficients(lab, c, obj, dimensions) for c in t.args]
    if t.op == 'term/mul':
        out = Counter()
        for x, y in product(a,b):
            lab.m.pay('multiply', len(x)+len(y)+1)
            need(len(x)+len(y) <= 8, 'degree limit')
            out[tuple(sorted(x+y))] += a[x]*b[y]
        return out
    out = Counter(a)
    for k in b:
        lab.m.pay('collect')
        out[k] += b[k] if t.op == 'term/add' else -b[k]
    return out


def cutoff(lab, poly, dims):
    # Relax guards. If coordinate j is at least s, all other coordinates
    # are at least one. Each projected polynomial bounds every such point.
    need(poly and min(poly.values()) >= 0, 'not certified monotone')
    d = max(map(len, poly))
    projected = [[0]*(d+1) for _ in range(dims)]
    for j, row in enumerate(projected):
        for powers, weight in poly.items():
            lab.m.pay('specialize', 1+len(powers))
            row[powers.count(j)] += weight
    common = [min(col) for col in zip(*projected)]
    need(any(common[1:]), 'no growing shared bound')
    def required(s):
        lab.m.pay('bound', len(common))
        return sum(w*s**j for j, w in enumerate(common))
    points = []
    def generate():
        if lab.library is None:
            yield lab.const(0)
        x = lab.var('shell')
        powers = [lab.const(1), x]
        for _ in range(2, d+1):
            powers.append(lab.t('mul', powers[-1], x))
        if lab.library is not None:
            yield from lab.library.propose(lab, 'future lower bound', powers)
            yield lab.const(0)
        for width in range(1, d+2):
            yield from recall(lab, 'future lower bound', powers[:width])
            while True:
                c = lab.fit([([s**i for i in range(width)], required(s)) for s in points], width)
                if c is None:
                    break
                yield fitted(lab, powers[:width], c)
    def verify(tree):
        return lab.feedback(points, d+1, violations(tree))

    def violations(tree):
        for s in range(1, d+2):
            value = lab.apply(tree, shell=s)
            if value != required(s):
                yield s, s, dict(shell=s, proposed=str(value), required=required(s))
    return lab.discover('future lower bound', dict(obstruction='unbounded inverse queries',
                        projected=projected), generate(), verify,
                        'The polynomial agrees at d+1 inputs with the coefficientwise lower envelope. '
                        'All coefficients are nonnegative, hence every unseen image is at least this bound.',
                        adaptive=True)


def independent(lab, t, v):
    lab.m.pay('independence')
    return t is not v and all(independent(lab, c, v) for c in t.args)


def repair_image(lab):
    q = lab.task
    need(q.op == 'term/minimum', 'no inverse minimum')
    v, dom, obj, pred = q.args
    need(obj is v and dom is lab.t('dom_integers', lab.const(1), lab.const(None))
         and pred.op == 'term/eq', 'not a positive minimum')
    fold, count_expr = pred.args
    needed = lab.apply(count_expr)
    need(type(needed) is int and needed > 0 and fold.op == 'term/count', 'not a positive count')
    t, box, cond = fold.args
    need(t is not v and box.op == 'term/dom_tuples' and 1 <= len(box.args) <= 8
         and all(axis is lab.t('dom_integers', lab.const(1), v) for axis in box.args), 'not a growing box')
    guard, equality = cond.args if cond.op == 'term/and' else (lab.const(True), cond)
    need(equality.op == 'term/eq' and equality.args[1] is v and independent(lab, guard, v),
         'dependent guard or missing image')
    image = equality.args[0]
    dims = len(box.args)
    op = cutoff(lab, coefficients(lab, image, t, dims), dims)
    hist, ready = Counter(), []
    for s in count(1):
        # Partition each shell by its first maximum to avoid duplicates.
        for pivot in range(dims):
            axes = [(s,) if j == pivot else range(1, s + int(j > pivot)) for j in range(dims)]
            for point in product(*axes):
                lab.m.pay('point', dims+1)
                env = {t.args[0].atom: point}
                if lab.apply(guard, **env) is not True:
                    continue
                y = lab.apply(image, **env)
                if y >= s:
                    lab.m.pay('bucket')
                    hist[y] += 1
                    if hist[y] == needed:
                        lab.m.pay('heap', (len(ready)+1).bit_length())
                        heappush(ready, y)
        while ready and hist[ready[0]] != needed:
            lab.m.pay('heap', len(ready).bit_length())
            heappop(ready)
        if ready:
            lower = lab.apply(op, shell=s+1)
            if ready[0] < lower:
                lab.detail.update(completed_shell=s, next_bound=lower, buckets=len(hist))
                return ready[0]
