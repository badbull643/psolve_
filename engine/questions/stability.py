"""Finite updateability (Foundations, Thm 23) and checked pullback repairs.

Features are columns indexed by state. Each action is a total successor map.
A failure is relative to this catalogue, not a proof about all encodings.
"""
from . import decisions


def validate(subject):
    if type(subject) is not dict or set(subject) != {'actions','features','mandatory'}:
        raise ValueError('expected actions, features and mandatory indices')
    actions, features, required = (subject[k] for k in ('actions','features','mandatory'))
    if (type(actions) is not list or not 1 <= len(actions) <= 16 or type(features) is not list
            or not 1 <= len(features) <= 64 or type(features[0]) is not list
            or not 1 <= len(features[0]) <= 128 or type(required) is not list
            or not all(type(i) is int and 0 <= i < len(features) for i in required)
            or len(required) != len(set(required))):
        raise ValueError('invalid feature catalogue')
    n = len(features[0])
    for column in features + actions:
        if (type(column) is not list or len(column) != n or
                not all(type(v) is int and v.bit_length() <= 96 for v in column)):
            raise ValueError('expected equal-length finite integer columns')
    if any(not 0 <= v < n for action in actions for v in action):
        raise ValueError('action leaves the state space')


def spec(item):
    subject = item['subject']
    validate(subject)
    limit = item.get('repairs', 0)
    if type(limit) is not int or not 0 <= limit <= 32:
        raise ValueError('expected 0..32 pullback repairs')
    result = dict(kind='stability', subject=subject, repairs=limit)
    if 'allow' in item:
        allow = item['allow']
        if type(allow) is not list or len(allow) != len(subject['features'][0]):
            raise ValueError('need one action set per state')
        decisions.validate([dict(x=[0], allow=a) for a in allow])
        result['allow'] = allow
    return result


def peel(features, actions, m):
    """Delete simultaneously within a round. Each witness uses that round's live set."""
    live = list(range(len(features)))
    trace = []
    n = len(features[0])
    while True:
        representatives = {}
        removed = {}
        m.pay('stability_round')
        for x in range(n):
            m.pay('stability_read', 1+len(live))
            code = tuple(features[i][x] for i in live)
            y = representatives.setdefault(code, x)
            if x == y:
                continue
            for a, move in enumerate(actions):
                m.pay('stability_compare', 1+len(live))
                for i in live:
                    if i not in removed and features[i][move[x]] != features[i][move[y]]:
                        removed[i] = dict(feature=i, pair=[y,x], action=a)
        if not removed:
            return live, trace
        trace.append(list(removed.values()))
        live = [i for i in live if i not in removed]


def tables(features, actions, live, m):
    """Construct a decoder and verify all transitions on the original states."""
    codes, index, state = [], {}, []
    for x in range(len(features[0])):
        m.pay('stability_encode', 1+len(live))
        code = tuple(features[i][x] for i in live)
        if code not in index:
            index[code] = len(codes)
            codes.append(list(code))
        state.append(index[code])
    updates = []
    for move in actions:
        row = [None]*len(codes)
        for x,y in enumerate(move):
            m.pay('stability_verify')
            before, after = state[x], state[y]
            if row[before] is not None and row[before] != after:
                raise ValueError('inconsistent transition')
            row[before] = after
        updates.append(row)
    return dict(codes=codes, state=state, updates=updates)


def solve(subject, limit, m):
    features = list(subject['features'])
    actions = subject['actions']
    required = set(subject['mandatory'])
    passes, additions = [], []
    while True:
        live, trace = peel(features, actions, m)
        missing = sorted(required.difference(live))
        passes.append(dict(survivors=live, deletions=trace, missing=missing))
        if not missing or len(additions) >= limit:
            break
        # The first round exhibits equal *full* input codes with different
        # successors. Its pullback separates that pair. Later rounds may
        # have forgotten an existing column, so always restart from the pool.
        witness = trace[0][0]
        i, a = witness['feature'], witness['action']
        m.pay('stability_pullback', len(actions[a]))
        column = [features[i][y] for y in actions[a]]
        x, y = witness['pair']
        if column[x] == column[y]:
            raise ValueError('invalid separating feature')
        additions.append(dict(feature=len(features), parent=i, action=a, pair=[x,y]))
        features.append(column)
    result = dict(value=not missing, original_feasible=not passes[0]['missing'],
                  passes=passes, additions=additions, survivors=live)
    if not missing:
        result.update(tables(features, actions, live, m))
    return result


def dispatch(g, node, m):
    s = node['spec']
    if 'allow' not in s:
        return solve(s['subject'], s['repairs'], m)
    # Share the completed stability proof across different action questions.
    base = g.need(node, {k:v for k,v in s.items() if k not in ('allow','elementary')})
    if not base['value']:
        return dict(value=False, reason='mandatory feature missing from tested pool')
    if len(base['survivors']) > 16:
        raise ValueError('decision interface supports up to 16 coordinates')
    m.pay('policy_rows', len(base['state'])*(1+len(base['survivors'])))
    rows = [dict(x=base['codes'][c] or [0], allow=a) for c,a in zip(base['state'],s['allow'])]
    policy = g.need(node, dict(kind='decide', rows=rows, elementary=s['elementary']))
    if 'program' in policy:
        decisions.verify(policy['program'], rows, m)
    return dict(value='program' in policy, policy=policy, survivors=base['survivors'])
