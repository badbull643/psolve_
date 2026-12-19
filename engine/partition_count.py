"""Count the smaller assignments using finite tables and separator states."""
from collections import Counter

from partition_input import reindex


def count(problem, part, stats):
    m = problem.m
    n = len(set(part))
    base = len(problem.symbols)
    ends = [[] for _ in range(n)]
    observation = getattr(problem.lab, 'observation', None)
    last = list(range(n)) if observation is None else None
    # On the diagonal a repeated read becomes one input. Multiple copies of
    # an identical constraint need only one test. Sum terms keep multiplicity.
    terms = Counter()
    for field, factors in enumerate([problem.constraints]+[fs for fs, _ in problem.sums]):
        for f in factors:
            scope, table = reindex(m, f, part, base)
            terms[field, scope, table] += 1
    for (field, scope, table), copies in terms.items():
        end = max(scope, default=0)
        ends[end].append((field, scope, table, copies))
        if last is not None:
            for i in scope:
                last[i] = max(last[i], end)
    if observation is not None:
        from observations import plan
        schedule = plan(m, n, (scope for _, scope, _ in terms), observation, stats)
    totals = len(problem.sums)
    layer = {((), (0,)*totals): 1}
    kept = ()
    stats.update(dimensions=n, peak=1, states=0)
    for i in range(n):
        keys = kept+(i,)
        live = schedule[i] if observation is not None else tuple(j for j in keys if last[j] > i)
        projection = [keys.index(j) for j in live]
        plans = [(k, [keys.index(j) for j in scope], values, copies)
                 for k, scope, values, copies in ends[i]]
        m.pay('plan_cut', 1+len(keys)*(len(keys)+sum(len(z[1]) for z in plans)))
        # Identical boundary assignments have the same effect for all totals.
        transitions = {}
        following = Counter()
        stats['states'] += len(layer)
        for (values, sums), ways in layer.items():
            m.pay('lookup', 1+len(values))
            if values not in transitions:
                options = []
                for x in range(base):
                    m.pay('assign')
                    env = values+(x,)
                    delta = [0]*totals
                    for field, slots, table, copies in plans:
                        m.pay('read_factor', 1+len(slots))
                        index = 0
                        for slot in slots:
                            index = base*index + env[slot]
                        if field:
                            delta[field-1] += copies*table[index]
                        elif not table[index]:
                            break
                    else:
                        options.append((tuple(env[j] for j in projection), delta))
                transitions[values] = options
            for new, delta in transitions[values]:
                m.pay('extend', 2+len(new)+totals+ways.bit_length()//64)
                updated = tuple(u+v for u, v in zip(sums, delta))
                following[new, updated] += ways
        kept, layer = live, following
        stats['peak'] = max(stats['peak'], len(layer))
    result = 0
    for (_, sums), ways in layer.items():
        m.pay('recover', 1+totals)
        if all(test(v) for v, (_, test) in zip(sums, problem.sums)):
            result += ways
    stats['count'] = result
    return result
