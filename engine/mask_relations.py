"""Finite Cartesian products. Project linear bounds and compile quantified filters."""
from invention import need
import mask_programs as programs


def clauses(t):
    if t.op == 'term/and':
        for c in t.args:
            yield from clauses(c)
    else:
        yield t


def integer(lab, t, env=None):
    need(t.op in ('term/const', 'term/add', 'term/mul', 'term/sub', 'term/neg', 'term/var'),
         'requires an integer expression')
    if t.op == 'term/const':
        x = t.args[0].atom
    elif t.op == 'term/var':
        x = (env or {}).get(t.args[0].atom)
    else:
        args = [integer(lab, c, env) for c in t.args]
        x = lab.apply(lab.t(t.op[5:], *(lab.const(v) for v in args)))
    need(type(x) is int and x.bit_length() <= 60, 'unbounded or non-integer coordinate')
    return x


def interval(lab, domain):
    need(domain.op == 'term/dom_integers', 'needs an integer interval')
    lo, hi = [integer(lab, x) for x in domain.args]
    need(lo <= hi and hi-lo < 65536, 'unsupported interval size')
    return lo, hi


def linear(lab, node, axes):
    lab.m.pay('linear')
    if node in axes:
        return (1, 0, 0) if node is axes[0] else (0, 1, 0)
    if node.op == 'term/neg':
        return tuple(-v for v in linear(lab, node.args[0], axes))
    if node.op == 'term/const':
        return 0, 0, integer(lab, node)
    need(node.op in ('term/add', 'term/sub', 'term/mul'), 'nonlinear predicate')
    a, b = [linear(lab, x, axes) for x in node.args]
    if node.op == 'term/mul':
        if any(a[:2]):
            a, b = b, a
        need(not any(a[:2]), 'product between coordinates')
        return tuple(a[2]*v for v in b)
    sign = 1 if node.op == 'term/add' else -1
    return tuple(u+sign*v for u, v in zip(a, b))


def rows(lab, bounds, axes, domains):
    limits = []
    for clause in bounds:
        need(clause.op in ('term/le', 'term/lt'), 'nonlinear outer condition')
        a, b, c = linear(lab, lab.t('sub', *clause.args), axes)
        limits.append((a, b, -c - int(clause.op == 'term/lt')))
    (x0, x1), (y0, y1) = domains
    # Clip x using the least possible contribution of y in each inequality.
    for a, b, c in limits:
        c -= min(b*y0, b*y1)
        if a > 0:
            x1 = min(x1, c//a)
        elif a < 0:
            x0 = max(x0, -((-c)//a))
        elif c < 0:
            return {}
    result = {}
    for x in range(x0, x1+1):
        lab.m.pay('clip', 1+len(limits))
        lo, hi = y0, y1
        for a, b, c in limits:
            if b > 0:
                hi = min(hi, (c-a*x)//b)
            elif b < 0:
                lo = max(lo, -((a*x-c)//b))
        if lo <= hi:
            result[x] = (lo, hi)
    return result


def residue(lab, atom, axes, var):
    need(atom.op in ('term/eq', 'term/ne'), 'not an equality test')
    z, r = atom.args
    if r.op == 'term/mod':
        z, r = r, z
    need(z.op == 'term/mod' and z.args[0] in axes and z.args[1] is var, 'not a coordinate residue')
    return axes.index(z.args[0]), integer(lab, r), atom.op == 'term/ne'


def progression(lo, hi, d, r):
    if not 0 <= r < d:
        return range(0)
    return range(lo+(r-lo)%d, hi+1, d)


def filter_rows(lab, tree, tests, domain, windows, masks, table):
    # Can the rejection circuit fire when no row coordinate hits a residue?
    # Decide by checking all possible truth assignments to the other inputs.
    x_tests = [(j, r, inv) for j, (axis, r, inv) in enumerate(tests) if axis == 0]
    sparse = not any((table >> bits) & 1 and all(((bits >> j) & 1) == inv for j, _, inv in x_tests)
                     for bits in range(1 << len(tests)))
    if not windows:
        return sparse
    x0, x1 = min(windows), max(windows)
    y0, y1 = min(z[0] for z in windows.values()), max(z[1] for z in windows.values())
    words = (y1-y0+64)//64
    full = (1 << (y1-y0+1))-1
    lab.m.pay('windows', (words+1)*len(windows))
    if not masks:
        for x, (lo, hi) in windows.items():
            masks[x] = ((1 << (hi-lo+1))-1) << (lo-y0)
    for d in range(domain[0], domain[1]+1):
        lab.m.pay('quantified_slice', 2+len(tests))
        active = windows
        if sparse:
            active = set()
            for _, r, _ in x_tests:
                seq = progression(x0, x1, d, r)
                lab.m.pay('row_index', len(seq))
                active.update(seq)
            if not active:
                continue
        columns = {}
        for j, (axis, r, inv) in enumerate(tests):
            if axis == 1:
                seq = progression(y0, y1, d, r)
                lab.m.pay('column_index', words + len(seq))
                data = bytearray((y1-y0+8)//8)
                for y in seq:
                    pos = y-y0
                    data[pos//8] |= 1 << (pos%8)
                value = int.from_bytes(data, 'little')
                columns[j] = full ^ value if inv else value
        cache = {}
        for x in active:
            lab.m.pay('row_filter', len(x_tests)+words)
            if not masks.get(x):
                continue
            pattern = tuple((x%d == r) ^ inv for _, r, inv in x_tests)
            if pattern not in cache:
                bits = iter(pattern)
                args = [columns[j] if j in columns else full if next(bits) else 0
                        for j in range(len(tests))]
                cache[pattern] = programs.apply(lab, tree, args, full)
            masks[x] &= ~cache[pattern]
    return sparse


def tuples(lab):
    var, domain, cond = lab.task.args
    need(len(domain.args) == 2, 'needs two axes')
    axes = [lab.t('index', var, lab.const(k)) for k in range(2)]
    bounds, filters = [], []
    for t in clauses(cond):
        (filters if t.op == 'term/forall' else bounds).append(t)
    need(filters, 'no quantified filter')
    windows = rows(lab, bounds, axes, [interval(lab, d) for d in domain.args])
    masks, sparse = {}, []
    for t in filters:
        v, d, predicate = t.args
        domain = interval(lab, d)
        need(v is not var and domain[0] > 0, 'shadowed binder or invalid modulus')
        atoms, tree = programs.synthesize(lab, predicate, lab.memory)
        tests = [residue(lab, a, axes, v) for a in atoms]
        sparse.append(filter_rows(lab, tree, tests, domain, windows, masks, lab.events[-1]['table']))
    lab.detail.update(mask_plan='quantified rows', sparse=sparse, rows=len(masks))
    return sum(z.bit_count() for z in masks.values())
