"""Infer a block operator from failed discrete derivative identities."""
from fractions import Fraction
from itertools import product

import translations as T
from invention import need, Refusal


def fit(m, rows, width):
    """Exact row reduction, with unconstrained coefficients set to zero."""
    return extend_fit(m, rows, width, {})


def extend_fit(m, rows, width, basis):
    """Append equations to a basis for the same columns, then backsolve."""
    for row, rhs in rows:
        m.pay('equation', width + 1)
        r = list(map(Fraction, [*row, rhs]))
        for i in range(width):
            if r[i] == 0:
                continue
            m.pay('eliminate', 2 * len(r))
            if i not in basis:
                basis[i] = [x / r[i] for x in r]
                break
            r = [a - r[i] * b for a, b in zip(r, basis[i])]
        else:
            if r[-1]:
                return None
    result = [0] * width
    for i in sorted(basis, reverse=True):
        m.pay('backsolve', 2 * width)
        result[i] = basis[i][-1] - sum(x*y for x, y in zip(basis[i][:-1], result))
    return result


def combine(lab, pairs):
    tree = None
    for c, factor in pairs:
        if not c:
            continue
        term = factor if c == 1 else lab.t('mul', lab.const(int(c.numerator)), factor)
        if c.denominator != 1:
            term = lab.t('div', term, lab.const(c.denominator))
        tree = term if tree is None else lab.t('add', tree, term)
    return tree if tree is not None else lab.const(0)


def fitted(lab, factors, coeff):
    tree = combine(lab, zip(coeff, factors))
    lab.recipes[tree] = [[c.numerator, c.denominator] for c in coeff]
    return tree


def recall(lab, goal, factors):
    # Only rebuild numeric coefficients in our locally typed basis. A forged
    # recipe must pass both the program hash and the new task's verifier.
    from invention import digest
    audit = lab.events[-1].get('library') if lab.library is not None else None
    if audit is not None:
        if goal != 'future lower bound':
            yield from lab.library.propose(lab, goal, factors)
        if audit['paused']:
            return
    for record in lab.prior:
        if audit is not None:
            lab.m.pay('recall_index')
        if record.get('goal') != goal:
            continue
        coeff = record.get('coefficients')
        if type(coeff) is not list or len(coeff) != len(factors):
            continue
        lab.m.pay('recall', len(coeff))
        if not all(type(p) is list and len(p)==2 and all(type(v) is int and v.bit_length()<=256
                   for v in p) and p[1] > 0 for p in coeff):
            continue
        tree = fitted(lab, factors, [Fraction(*p) for p in coeff])
        if digest(lab.a.pack(tree)) == record.get('id'):
            if audit is not None:
                audit['attempts'] += 1
            lab.recalled.add(tree)
            yield tree


def degree(node, x, h, m):
    m.pay('degree')
    if node.op == 'term/const' and type(node.args[0].atom) is int:
        return 0
    if node.op == 'term/var' and node.args[0].atom == x:
        return 1
    if node.op in ('term/add', 'term/sub', 'term/mul'):
        ds = [degree(c, x, h, m) for c in node.args]
        return sum(ds) if node.op == 'term/mul' else max(ds)
    if node.op == 'term/neg':
        return degree(node.args[0], x, h, m)
    if node.op in ('term/floordiv', 'term/mod'):
        # Require a numeric expression and an exactly constant increment.
        for child in node.args:
            degree(child, x, h, m)
        return int(T.translation(node, x, h, m)[1] != 0)
    raise T.Unknown


def learn_sum(lab, d, h):
    # Basis functions vanish at zero. A failed derivative equality gives
    # a new linear constraint. Grow the grammar only after inconsistency.
    failures = []
    def generate():
        n = lab.var('n')
        sizes = list(range(1, d+2))
        if any(p.get('goal') == 'discrete primitive' and isinstance(p.get('coefficients'), list)
               and len(p['coefficients']) == (d+1)**2 for p in lab.prior):
            sizes = [d+1]
        for size in sizes:
            terms = list(product(range(size), range(1, size+1)))
            powers = [lab.const(1), n]
            for _ in range(2, size+1):
                powers.append(lab.t('mul', powers[-1], n))
            factors = [lab.t('mul', lab.var('y'+str(i)), powers[j]) for i, j in terms]
            if size == d+1:
                yield from recall(lab, 'discrete primitive', factors)
            if size == 1:
                yield lab.const(0)
            while True:
                rows = [([i**k * ((v+1)**j - v**j) for i, j in terms], v**k) for k, v in failures]
                coeff = lab.fit(rows, len(terms))
                if coeff is None:
                    break
                yield fitted(lab, factors, coeff)

    def verify(tree):
        return lab.feedback(failures, (d+1)**2, violations(tree))

    def violations(tree):
        for k in range(d+1):
            env = {'y'+str(i): i**k for i in range(d+1)}
            prev = lab.apply(tree, n=0, **env)
            need(prev == 0, 'invalid initial value')
            for v in range(d+1):
                val = lab.apply(tree, n=v+1, **env)
                if val-prev != v**k:
                    error = dict(power=k, n=v, increment=str(val-prev), expected=v**k)
                    yield (k, v), k*(d+1)+v+1, error
                prev = val
    return lab.discover('discrete primitive', dict(stride=h, degree=d, obstruction='nonconstant shift'),
                        generate(), verify,
                        'Zero initial value and linear in samples. On each monomial the first difference '
                        'has degree at most d and agrees at d+1 distinct arguments.', adaptive=True)


def repair_sum(lab):
    q = lab.task
    need(q.op == 'term/total' and q.args[1].op == 'term/dom_integers', 'no interval sum')
    x, dom, body, cond = q.args
    need(cond in (lab.const(True), lab.const(None)), 'conditional sum')
    lo, hi = [lab.apply(z) for z in dom.args]
    need(type(lo) is type(hi) is int and hi >= lo, 'invalid interval')
    name = x.args[0].atom
    steps = {1, *T.literals(body, lab.m)}
    for a, b in product(sorted(steps), repeat=2):
        lab.m.pay('compose')
        steps.add(a*b)
    for h in sorted(steps):
        if h > hi-lo:
            raise Refusal('no usable stride')
        try:
            d = degree(body, name, h, lab.m)
        except T.Unknown:
            continue
        if 2 <= d <= 4:
            break
    else:
        raise Refusal('no higher-order stride')
    lab.detail.update(stride=h, degree=d)
    tree = learn_sum(lab, d, h)
    blocks, extra = divmod(hi-lo+1, h)
    groups = {}
    for i in range(h):
        lab.m.pay('accumulate', d+2)
        samples = groups.setdefault(blocks + int(i < extra), [0]*(d+1))
        for k in range(d+1):
            samples[k] += lab.apply(body, **{name: lo+i+k*h})
    lab.detail['group_samples'] = groups
    return sum(lab.apply(tree, n=count, **{'y'+str(i): v for i, v in enumerate(ys)})
               for count, ys in groups.items())
