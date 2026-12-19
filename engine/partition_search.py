"""Search for a checked linear representation of finite counting problems.

Each candidate coordinate partition represents a smaller counting problem.
No rotation arithmetic, cycle formula, target values or task names enter here.
The generators come from equality observations in the mission. The closure
under joining them provides an exhaustive set of abstract test cases.
"""
from collections import Counter
from fractions import Fraction

from invention import need
from invent_sum import fit, fitted, recall

GOAL = 'weighted coordinate partitions'


def canonical(values):
    labels = {}
    return tuple(labels.setdefault(v, len(labels)) for v in values)


def merge(m, part, pairs):
    """Add identifications to an existing equivalence relation."""
    m.pay('join', len(part)+len(pairs))
    parent = list(range(len(part)))

    def root(x):
        while x != parent[x]:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for a, b in pairs:
        parent[root(part[a])] = root(part[b])
    return canonical(root(x) for x in part)


def edges(part):
    first, pairs = {}, []
    for i, x in enumerate(part):
        anchor = first.setdefault(x, i)
        if i != anchor:
            pairs.append((i, anchor))
    return pairs


def close(m, identity, generators):
    """List joins of simultaneous tests, with one generating set apiece."""
    parts = {identity: ()}
    for p in generators:
        links = edges(p)
        for earlier, recipe in list(parts.items()):
            joined = merge(m, earlier, links)
            if joined not in parts or len(parts[joined]) > len(recipe)+1:
                parts[joined] = recipe+(p,)
            need(len(parts) <= 128, 'partition closure exceeds capacity')
    return parts


def action(m, identity, maps):
    group = sorted(set(maps) | {identity})
    need(len(group) <= 96, 'action too large')
    known = set(group)
    for g in group:
        need(tuple(sorted(g)) == identity, 'coordinate map is not bijective')
        for h in group:
            m.pay('compose_map', len(g))
            need(tuple(g[i] for i in h) in known, 'incomplete action')
    return group


def obligations(m, space, group, strict, filters):
    """Return integer test rows. Include even symbolically possible profiles.

    Without a leader the group is the identity and tests are pointwise.
    With a leader, sum over all relabellings. A minimum occurs once per
    stabilizing map (strict comparisons reject ties). All local factors must
    have been checked separately for invariance. Equality filters on a
    leader must likewise be constant throughout each abstract orbit.
    """
    parts = list(space)
    columns = {p: i for i, p in enumerate(parts)}
    # The signature of every assignment matches the join of the tests it
    # satisfies. Any joining of tests is therefore also decided by that row.
    links = [edges(p) for p in parts]
    signatures = {}
    for p in parts:
        mask = 0
        for j, pairs in enumerate(links):
            m.pay('refinement', 1+len(pairs))
            if all(p[a] == p[b] for a, b in pairs):
                mask |= 1 << j
        signatures[p] = mask
    rows = []
    seen = set()
    for p in parts:
        if p in seen:
            continue
        images = Counter()
        for g in group:
            m.pay('transform_profile', len(p))
            q = canonical(p[i] for i in g)
            need(q in signatures, 'equality space not closed under action')
            images[q] += 1
        seen.update(images)
        outcomes = set()
        row = [0]*len(parts)
        for q, multiplicity in images.items():
            mask = signatures[q]
            outcomes.add(all(test(lambda u: (mask >> columns[u]) & 1) for test in filters))
            m.pay('measure_profile', len(parts))
            for j in range(len(parts)):
                row[j] += multiplicity * ((mask >> j) & 1)
        need(len(outcomes) == 1, 'filter changes under action')
        ties = 0
        for g in group:
            m.pay('compare_image', len(p))
            ties += all(p[i] == p[j] for i, j in enumerate(g))
        rhs = ties if True in outcomes and (not strict or ties == 1) else 0
        rows.append((row, rhs))
    return rows


def extend(m, rows, simple, available, info, space, parts):
    """Use a dependence among observations to select each new feature.

    A transformed row with zeroes on the active columns and a nonzero RHS
    proves no linear return using those columns can work. Pick a join which
    separates that very row. Keep its coefficients on the original cases
    so the evidence is independently checkable without repeating elimination.
    """
    residuals = []
    for i, (row, rhs) in enumerate(rows):
        m.pay('initial_row', len(available))
        residuals.append(({j: Fraction(row[j]) for j in available if row[j]},
                          Fraction(rhs), {i: Fraction(1)}))

    def subtract(a, b, multiplier):
        m.pay('reduce', 1+2*len(b))
        for k, v in b.items():
            a[k] = a.get(k, 0)-multiplier*v
            if not a[k]:
                del a[k]

    basis = {}
    def pivot(j):
        m.pay('find_pivot', len(residuals))
        index = next((i for i, (r, _, _) in enumerate(residuals) if j in r), None)
        if index is None:
            return
        source, value, proof = residuals.pop(index)
        scale = source[j]
        m.pay('normalize', 1+len(source)+len(proof))
        source = {k: v/scale for k, v in source.items()}
        proof = {k: v/scale for k, v in proof.items()}
        value /= scale
        basis[j] = source, value
        for i, (row, rhs, derivation) in enumerate(residuals):
            if j in row:
                multiplier = row[j]
                subtract(row, source, multiplier)
                subtract(derivation, proof, multiplier)
                residuals[i] = (row, rhs-multiplier*value, derivation)

    for j in simple:
        pivot(j)
    location = {p: i for i, p in enumerate(parts)}
    steps = info['extensions'] = []
    while True:
        m.pay('find_failure', 1+len(residuals))
        failed = next((r for r in residuals if r[1]), None)
        if failed is None:
            break
        row, rhs, proof = failed
        need(row, 'no separating partition in closure')
        # The witness rules out all old columns. Try smaller compositions
        # first, then prefer fewer independent coordinates for execution.
        j = min(row, key=lambda i: (len(space[parts[i]]), len(set(parts[i])), i))
        steps.append(dict(column=j, join=[location[p] for p in space[parts[j]]],
                          witness=[[i, v.numerator, v.denominator] for i, v in sorted(proof.items())],
                          required=str(rhs), separation=str(row[j])))
        pivot(j)

    solution = [0]*len(parts)
    for j, (source, value) in reversed(basis.items()):
        m.pay('substitute', 1+len(source))
        solution[j] = value - sum(solution[k]*v for k, v in source.items() if k != j)
    return solution


def synthesize(lab, space, group, strict, filters, mode):
    """Generate only from cheaper observations until a counterexample requires more."""
    m = lab.m
    rows = obligations(m, space, group, strict, filters)
    parts = list(space)
    names = ['q'+str(i) for i in range(len(parts))]
    variables = [lab.var(name) for name in names]
    # Prefer original generators, then lower-dimensional subproblems.
    order = sorted(range(len(parts)), key=lambda i: (len(space[parts[i]]) > 1, len(set(parts[i]))))
    available, seen = [], set()
    for i in order:
        m.pay('compare_column', len(rows))
        column = tuple(r[i] for r, _ in rows)
        if column not in seen:
            seen.add(column)
            available.append(i)
    simple = [i for i in available if len(space[parts[i]]) <= 1]
    failures = []
    info = dict(partitions=[list(p) for p in parts], cases=len(rows), distinct=len(available),
                primary=simple, equations=rows, mode=mode)
    lab.detail['partition_system'] = info

    def candidates():
        if mode == 'average':
            # A supplied baseline, checked by the same obligations. It has
            # no access to the learned coefficients.
            need(len(group) > 1, 'no action to average')
            counts = Counter(merge(m, parts[0], list(enumerate(g))) for g in group)
            yield fitted(lab, variables, [Fraction(counts[p], len(group)) for p in parts])
            return
        if mode == 'search':
            yield from recall(lab, GOAL, variables)
        yield fitted(lab, variables, [0]*len(parts))
        while True:
            system = [([rows[j][0][i] for i in simple], rows[j][1]) for j in failures]
            solution = fit(m, system, len(simple))
            if solution is None:
                info['inconsistent'] = dict(columns=simple, cases=failures.copy())
                if mode == 'search':
                    coeff = extend(m, rows, simple, available, info, space, parts)
                    yield fitted(lab, variables, coeff)
                return
            coefficients = [0]*len(parts)
            for i, c in zip(simple, solution):
                coefficients[i] = c
            yield fitted(lab, variables, coefficients)

    def check(program):
        return lab.feedback(failures, len(rows), violations(program))

    def violations(program):
        for j, (row, required) in enumerate(rows):
            m.pay('check_profile', len(row))
            actual = lab.run.value(program, dict(zip(names, row)))
            if actual != required:
                yield j, j+1, dict(case=j, actual=str(actual), required=required)

    tree = lab.discover(GOAL, dict(obstruction='nonlocal comparisons', actions=len(group)),
                        candidates(), check,
                        'Linear identity on every generated equality profile, summed over '
                        'verified invariant relabellings. Each selected coordinate block is assigned once.',
                        adaptive=True)
    return tree, [(name, part) for name, part, (a, _) in zip(names, parts, lab.recipes[tree]) if a]


def represent(lab):
    from partition_input import Problem
    from partition_count import count
    if lab.representation == 'search' and lab.memory:
        lab.prior = [*lab.prior, *lab.memory.get('partitions', [])]
    problem = Problem(lab)
    group = action(lab.m, problem.identity, problem.maps)
    problem.verify_invariance(group)
    space = close(lab.m, problem.identity, problem.generators)
    tree, selected = synthesize(lab, space, group, problem.strict, problem.filters,
                                lab.representation)
    details = {}
    lab.detail['quotients'] = details
    values = {}
    for name, part in selected:
        details[name] = {}
        values[name] = count(problem, part, details[name])
    answer = lab.run.value(tree, values)
    need(type(answer) is int and answer >= 0, 'invalid reconstructed count')
    return answer
