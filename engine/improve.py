"""Self-modification between generations (BASELINE B9 part 2, B10).

The engine proposes edits to its own state (engine/state.py), each a single change:

- an integer constant anywhere in an entry's expression is doubled, halved, or moved by one;
- a symbol choice is switched to one of its declared alternatives;
- two neighbouring routes in route_order swap places.

The orchestrator (harness/stage1/improve_generation.py) replays the engine's own records of earlier training
problems under each proposal and scores it. A proposal is adopted only by the adoption rule below; the parent
state stays on record for rollback, and the child records the parent's digest and what changed.

A knowledge proposal (engine/knowledge.py) is tried every round too, scored out of sample.

Declared seed parts (supplied, to become part of the state in B9 part 3): the edit operators, how many
proposals are tried, untried-first ordering, and the adoption rule.
"""
import hashlib
import random

ALTERNATIVES = {'oc_and_order': ('as-written', 'right-first'),
                'oc_subsets_order': ('by-size', 'by-inclusion'),
                'oc_enumeration': ('enumerate', 'grow'),
                'sc_coverage': ('on', 'off')}
PROPOSALS = 12


def _consts(t, path=()):
    """Paths to integer constants inside an expression."""
    if t.op == 'term/const':
        v = t.args[0].atom
        if type(v) is int:
            yield path, v
        return
    if t.op in ('state/symbol',):
        return
    for i, c in enumerate(t.args):
        if c.kind == 'apply':
            yield from _consts(c, path + (i,))


def _rebuild(a, t, path, value):
    if not path:
        return a.call('term/const', a.datum(value))
    i = path[0]
    kids = [(_rebuild(a, c, path[1:], value) if j == i else c) for j, c in enumerate(t.args)]
    return a.call(t.op, *kids)


def neighbours(state):
    """Every single-edit change to the state, as (description, replace) pairs for State.derive."""
    out = []
    for name in sorted(state.entries):
        expr, _ = state.entries[name]
        if name in ALTERNATIVES:
            current = expr.args[0].atom
            for alt in ALTERNATIVES[name]:
                if alt != current:
                    out.append((f'{name}: {current} -> {alt}', {name: alt}))
            continue
        if name == 'route_order':
            names = [c.args[0].atom for c in expr.args]
            for i in range(len(names) - 1):
                swapped = names[:i] + [names[i + 1], names[i]] + names[i + 2:]
                out.append((f'route_order: swap {names[i]} and {names[i + 1]}',
                            {name: (lambda a, s=swapped: a.call('state/seq', *(a.call('state/symbol', a.datum(x))
                                                                            for x in s)))}))
            continue
        for path, v in _consts(expr):
            for new in sorted({v * 2, v // 2, v + 1, v - 1} - {v}):
                if new < 0 or (v > 0 and new == 0):
                    continue
                where = f'[{".".join(map(str, path))}]' if path else ''
                out.append((f'{name}{where}: {v} -> {new}',
                            {name: (lambda a, old, p=path, x=new: _rebuild(a, old, p, x))}))
    return out


def propose(state, generation, k=PROPOSALS, tried=()):
    """k single edits: ones not tried in earlier rounds of this series first (the engine's own records), then
    the rest; each group in a deterministic order seeded by the parent state's digest and the generation."""
    pool = neighbours(state)
    seed = int(hashlib.sha256(f'{state.digest}|{generation}'.encode()).hexdigest()[:16], 16)
    rng = random.Random(seed)
    tried = set(tried)
    fresh = [p for p in pool if p[0] not in tried]
    old = [p for p in pool if p[0] in tried]
    rng.shuffle(fresh)
    rng.shuffle(old)
    return (fresh + old)[:k], len(pool)


def key(score):
    """Rank proposals: most solved, then fewest wrong, then least work."""
    return (-score['solved'], score['wrong'], score['paid'])


def adopt(parent, best):
    """Seed adoption rule (BASELINE A6: checked solutions per unit of work): no more wrong answers, and either
    strictly more problems solved, or as many solved with strictly less work. parent and best must be scored on
    the same problems."""
    if best['wrong'] > parent['wrong']:
        return False
    return best['solved'] > parent['solved'] or (best['solved'] == parent['solved'] and best['paid'] < parent['paid'])


def gain(parent, cand):
    """How much better cand is than its own parent score, for ranking proposals scored on different problems:
    more solved first, then fewer wrong, then more work saved."""
    return (cand['solved'] - parent['solved'], parent['wrong'] - cand['wrong'], parent['paid'] - cand['paid'])
