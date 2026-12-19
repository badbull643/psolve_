"""Discovery over the portfolio language. Only checked training records enter here.

The harness supplies replay(state, batch), returning observations without
answers. Search edits both the list of guarded calls and the B expressions
that rank and admit edits. A failed probe is never a proof of impossibility.
"""
from collections import defaultdict
from itertools import product

import portfolio as P
from psolve import base_objects as O
from psolve.universal_discovery import Meter
import own_cases


def score(rows):
    return dict(solved=sum(r['status'] == 'solved' for r in rows),
                wrong=sum(r['status'] == 'wrong' for r in rows),
                work=sum(r['paid'] for r in rows))


def delta(old, new):
    return dict(gain=new['solved'] - old['solved'], saving=old['work'] - new['work'],
                errors=new['wrong'] - old['wrong'])


def utility(d):
    return (d['gain'], -d['errors'], d['saving'])


def safe(d):
    return d['errors'] <= 0 and (d['gain'] > 0 or d['gain'] == 0 and d['saving'] > 0)


def abstract(signatures):
    """Anti-unification over root and domain, independently of identifier spelling."""
    return [col[0] if len(set(col)) == 1 else '*' for col in zip(*signatures)]


def procedures():
    # Cartesian construction of typed terms. No family tags or answer tables.
    yield ['evaluate', 'input']
    for depth in (1, 2):
        yield ['shift', depth]
    for order, projection in product(('forward', 'reverse', 'connected'), ('project', 'retain')):
        yield ['fold', order, projection]


def proposals(parent, records, probe):
    """Test fragments at points of failure, abstract successes, then compose.

    Probe evaluates ONE metered call with no fallback. Grouping by witness
    bounds repair work independently of how often one task shape repeats.
    """
    seen = set()
    evidence = []
    current = parent.value('agenda')
    groups = defaultdict(list)
    for r in sorted(records, key=lambda x: (x['status'] == 'solved', -x['paid'])):
        key = tuple(r['signature'])
        if key in seen or (r['status'] == 'solved' and r['paid'] < 25000):
            continue
        seen.add(key)
        for p in procedures():
            if any(P.matches(c, key) and c[3][2] == p and c[3][1] >= 900000 for c in current):
                continue
            # Discharge a cost obligation by trying a larger share on a
            # subsequent round, including when a past rule ran out of work.
            limit = 900000 if p[0] != 'evaluate' else 100000
            if any(P.matches(c, key) and c[3][2] == p for c in current):
                limit = 900000
            if p[0] == 'fold' and p[-1] == 'retain':
                limit = 15000
            trial = probe(r, p, limit)
            evidence.append(dict(task=r['index'], signature=list(key), obligation=r['obligation'],
                                 procedure=p, cap=limit, **trial))
            if trial['status'] == 'solved' and (r['status'] != 'solved' or trial['paid'] < r['paid']):
                groups[tuple(p)].append((key, limit, r['paid'] - trial['paid']))
    # One economical representative of each operation, including its inferred
    # applicability condition. Retain non-dominated alternatives in the log.
    candidates = {}
    for p, observations in groups.items():
        support = len(observations)
        item = P.rule(*abstract([v[0] for v in observations]), max(v[1] for v in observations), list(p))
        if item in current:
            continue
        value = (support, sum(v[2] for v in observations))
        if p[0] not in candidates or value > candidates[p[0]][0]:
            candidates[p[0]] = (value, item)
    for (_, item) in candidates.values():
        # Replace dominated versions of the same call. The parent is immutable.
        new = [item] + [c for c in current if not (c[1:3] == item[1:3] and c[3][2] == item[3][2])]
        yield new, len(groups[tuple(item[3][2])]), evidence
    if not candidates:
        yield None, 0, evidence


def controllers(parent, allow_meta):
    rank, accept = (P.code(parent.entries[k][0]) for k in ('propose_score', 'admit'))
    yield rank, accept
    if not allow_meta:
        return
    # Rewrite the current scoring tree by composing it with another input.
    for f in ('gain', 'support', 'saving'):
        for op in ('add', 'sub'):
            new = [op, ['mul', 100000000, f], rank]
            yield new, accept
            yield new, ['and', accept, ['lt', 0, 'gain']]


def choose(trials, rank, accept, meter):
    a = O.Arena(meter)
    r, admit = P.formula(a, rank), P.formula(a, accept)
    runner = own_cases.Run(meter)
    choices = []
    for i, t in enumerate(trials):
        d = t['fit']
        if runner.value(admit, d) is True:
            value = runner.value(r, dict(d, support=t['support'], size=len(t['agenda'])))
            choices.append((value, -i))
    return -max(choices)[1] if choices else None


def improve(parent, batches, probe, replay, allow_meta=True):
    """Fit on one training batch, compare counterfactual choices on another."""
    meter = Meter(2000000)
    arena = O.Arena(meter)
    # B records can be inspected and persisted without retaining a reference.
    records = arena.value(arena.datum(batches[0]))
    log = dict(parent=parent.digest, trials=[], controllers=[], training_work=0)
    old = [score(rows) for rows in batches]
    for agenda, support, evidence in proposals(parent, records, probe):
        log['probes'] = evidence
        if agenda is None:
            break
        book = parent.value('projection_book')
        for probe_row in evidence:
            learned = probe_row.get('projection')
            if (learned and probe_row['status'] == 'solved' and
                    probe_row['procedure'] == agenda[0][3][2] and learned not in book):
                book.append(learned)
        child = parent.derive('trial', 'engine: compose', {'agenda': lambda a: P.expr(a, agenda),
                                                          'projection_book': lambda a: P.expr(a, book)})
        fit, check = [score(replay(child, b)) for b in (0, 1)]
        log['training_work'] += fit['work'] + check['work']
        log['trials'].append(dict(agenda=agenda, book=book, support=support, fit=delta(old[0], fit),
                                  validation=delta(old[1], check), state=child.digest))
    log['training_work'] += sum(r['paid'] for r in log['probes'])
    best = None
    for rank, accept in controllers(parent, allow_meta):
        index = choose(log['trials'], rank, accept, meter)
        log['controllers'].append(dict(rank=rank, admit=accept, choice=index))
        if index is None:
            continue
        t = log['trials'][index]
        if not safe(t['validation']) or not safe(t['fit']):
            continue
        value = utility(t['validation'])
        if best is None or value > best[0]:
            best = value, index, rank, accept
    log['controller_work'] = meter.paid
    log['training_work'] += meter.paid
    if best is None:
        log.update(adopted=None, child=parent.digest, meta_changed=False)
        return parent, log
    _, i, rank, accept = best
    t = log['trials'][i]
    meta = (rank, accept) != next(controllers(parent, False))
    child = parent.derive('policy-' + str(len(t['agenda'])), 'engine: witnessed repair and paired replay',
                          {'agenda': lambda a: P.expr(a, t['agenda']),
                           'projection_book': lambda a: P.expr(a, t['book']),
                           'propose_score': lambda a: P.formula(a, rank),
                           'admit': lambda a: P.formula(a, accept)})
    log.update(adopted=i, child=child.digest, meta_changed=meta, rank=rank, admit=accept)
    return child, log
