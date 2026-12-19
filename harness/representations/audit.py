"""Check recorded linear identities, separating witnesses and final arithmetic.

This uses ordinary Python fractions, independent of the solver's interpreter.
It checks the derivation conditional on the recorded finite system. Comparing
the complete result to an independent answer tests the compiler and counter.
"""
from fractions import Fraction


def check(ok, message):
    if not ok:
        raise ValueError(message)


def join(partitions, indices):
    n = len(partitions[0])
    classes = [{i} for i in range(n)]
    for j in indices:
        p = partitions[j]
        for i in range(n):
            merged = classes[i] | classes[p.index(p[i])]
            for v in merged:
                classes[v] = merged
    keys = [min(s) for s in classes]
    return [sorted(set(keys)).index(x) for x in keys]


def audit(evidence, answer):
    info = evidence['details']['partition_system']
    rows = info['equations']
    partitions = info['partitions']
    active = set(info['primary'])
    for step in info.get('extensions', []):
        j = step['column']
        check(join(partitions, step['join']) == partitions[j], 'wrong coordinate join')
        w = [(i, Fraction(a, b)) for i, a, b in step['witness']]
        def value(k):
            return sum(c*rows[i][0][k] for i, c in w)
        check(all(value(k) == 0 for k in active), 'does not rule out previous basis')
        check(sum(c*rows[i][1] for i, c in w) == Fraction(step['required']) != 0,
              'target does not separate')
        check(value(j) == Fraction(step['separation']) != 0, 'new feature does not separate')
        active.add(j)
    op = next(o for o in evidence['operations'] if o['goal'] == 'weighted coordinate partitions'
              and o['accepted'])
    coeff = [Fraction(a, b) for a, b in op['coefficients']]
    check(len(partitions) == len(coeff), 'coefficient count')
    if info['mode'] != 'average' and not op['reused']:
        check(all(not c or i in active for i, c in enumerate(coeff)), 'undocumented column')
    for r, target in rows:
        check(len(r) == len(coeff) and sum(a*b for a, b in zip(r, coeff)) == target,
              'linear identity mismatch')
    counts = evidence['details']['quotients']
    check(set(counts) == {'q'+str(i) for i, c in enumerate(coeff) if c}, 'subproblem set')
    value = 0
    for i, c in enumerate(coeff):
        if c:
            data = counts['q'+str(i)]
            check(data['dimensions'] == len(set(partitions[i])), 'wrong dimension')
            value += c*data['count']
    check(value == answer, 'return mismatch')
