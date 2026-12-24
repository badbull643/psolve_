"""Tactics as data: the prover's strategy is a program the engine can read, change and test.

A program maps each kind of goal to an ordered list of moves:

    {'pre': [...], 'ge': [...], 'eq': [...], 'ne': [...], 'true': [...], 'and': [...], 'or': [...],
     'implies': [...], 'not': [...], 'forall': [...], 'exists': [...]}

A move is {'move': name, 'commit': bool, 'params': {...}, 'when': {...}}. For a goal the prover runs 'pre' and then
the goal's own list, in order. A move returns a proof of the goal, or nothing (it does not apply, or found nothing),
or fails. A failed move's steps are taken back and the next move is tried, unless the move commits, in which case
the goal fails. 'when' restricts a move to goals with given features (see `features`): for example
{'max_vars': 3} or {'odd_terms': True}.

Moves are the prover's primitives (`Prover.move_<name>` in prover.py). DEFAULT is the hand-written prover as a
program, move for move; it is kept as the control. POOL lists primitives that DEFAULT does not use, from which a
learner may build other programs (learn.py). Nothing a program does is trusted: every proof is checked by the
boundary.
"""
import copy
import json

DEFAULT = {
    'pre': [{'move': 'closed', 'commit': True}, {'move': 'substitute_eq', 'commit': True}],
    'ge': [{'move': 'ge_direct'}, {'move': 'lemma'}, {'move': 'amgm'}, {'move': 'cover'}, {'move': 'with_signs'}],
    'eq': [{'move': 'eq_direct'}, {'move': 'cover'}, {'move': 'with_signs'}],
    'ne': [{'move': 'ne_direct'}, {'move': 'cover'}, {'move': 'with_signs'}],
    'true': [{'move': 'true'}],
    'and': [{'move': 'and', 'commit': True}],
    'or': [{'move': 'or_left'}, {'move': 'or_right'}],
    'implies': [{'move': 'intro', 'commit': True}],
    'not': [{'move': 'refute', 'commit': True}],
    'forall': [{'move': 'division', 'commit': True}, {'move': 'generalize', 'commit': True}],
    'exists': [{'move': 'witness', 'params': {'sources': ['solved', 'fit', 'library', 'polys']}},
               {'move': 'residues', 'commit': True, 'params': {'moduli': [2, 3, 4, 6]}}],
}

KINDS = tuple(DEFAULT)

# Primitives, and which goal kinds each may be used for. DEFAULT uses some; the rest are the pool.
MOVES = {
    'closed': ('pre',), 'substitute_eq': ('pre',),
    'ge_direct': ('ge',), 'lemma': ('ge',), 'amgm': ('ge',),
    'eq_direct': ('eq',), 'ne_direct': ('ne',),
    'cover': ('ge', 'eq', 'ne'), 'with_signs': ('ge', 'eq', 'ne'),
    'true': ('true',), 'and': ('and',), 'or_left': ('or',), 'or_right': ('or',), 'intro': ('implies',),
    'refute': ('not',), 'division': ('forall',), 'generalize': ('forall',),
    'witness': ('exists',), 'residues': ('exists', 'ge', 'eq', 'ne', 'pre', 'or'),
    # In no default list:
    'sign_split': ('ge', 'eq', 'ne'),          # cases x <= -1 and x >= 0 on a variable with an odd exponent
    'unit_split': ('ge', 'eq', 'ne'),          # cases x <= c - 1 and x >= c around a small integer c
    'contradiction': ('pre',),                 # the hypotheses contradict each other
    'enumerate': ('ge', 'eq', 'ne', 'or', 'and', 'exists'),   # a bounded variable, one case per value
    'decide': ('or',),                         # not H or C: decide H's atoms and remainders by cases
}
POOL = ('sign_split', 'unit_split', 'residues', 'contradiction', 'enumerate', 'decide')

PARAMS = {
    'witness': {'sources': [['solved', 'fit', 'library', 'polys'], ['solved', 'library', 'fit', 'polys'],
                            ['library', 'solved', 'fit', 'polys'], ['solved', 'fit', 'polys'],
                            ['solved', 'fit', 'library']]},
    'residues': {'moduli': [[2, 3, 4, 6], [2], [3], [4], [6], [2, 3], [4, 8], [2, 4, 8], [3, 9], [5]],
                 'over': ['goal', 'hyps']},
    'sign_split': {'at': [0, 1, -1]},
    'unit_split': {'at': [1, 2, -1]},
    'enumerate': {'width': [12, 4, 30]},
}

FEATURES = ('max_vars', 'min_degree', 'odd_terms', 'closed', 'has_eq')


def copy_program(p):
    return copy.deepcopy(p)


def text(p):
    return json.dumps(p, sort_keys=True)


def check(p):
    """Validate a program: known kinds and moves, each move used for a kind it applies to, small parameters."""
    if type(p) is not dict or set(p) - set(KINDS) or len(text(p)) > 20_000:
        raise ValueError('invalid tactic program')
    for kind, moves in p.items():
        if type(moves) is not list or len(moves) > 16:
            raise ValueError('invalid tactic program')
        for m in moves:
            if type(m) is not dict or set(m) - {'move', 'commit', 'params', 'when'}:
                raise ValueError('invalid tactic program')
            if m.get('move') not in MOVES or kind not in MOVES[m['move']]:
                raise ValueError(f'move {m.get("move")} cannot be used for {kind}')
            if type(m.get('commit', False)) is not bool or type(m.get('params', {})) is not dict:
                raise ValueError('invalid tactic program')
            if type(m.get('when', {})) is not dict or set(m.get('when', {})) - set(FEATURES):
                raise ValueError('invalid tactic program')
    return p


def features(given, phi, S):
    """What `when` can test about a goal."""
    free = S.free(phi)
    out = dict(vars=len(free), closed=not free, has_eq=any(g[0] == 'eq' for g in given))
    if phi[0] in S.ATOMS:
        p = S.thaw(phi[1])
        out['degree'] = max((sum(k for _, k in m) for m in p), default=0)
        out['odd_terms'] = any(any(k % 2 for _, k in m) for m in p)
    else:
        out['degree'], out['odd_terms'] = 0, False
    return out


def admits(when, f):
    for k, v in (when or {}).items():
        if k == 'max_vars' and f['vars'] > v:
            return False
        if k == 'min_degree' and f['degree'] < v:
            return False
        if k in ('odd_terms', 'closed', 'has_eq') and f[k] != v:
            return False
    return True
