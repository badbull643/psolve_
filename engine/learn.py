"""Learning methods: the engine changes its own tactic program (tactics.py), and the procedure that proposes the
changes is itself data that can be changed and tested the same way.

Level 1, the program. A proposer suggests a change: insert a move (from the program's own moves or the pool), delete
one, swap two, change a parameter, or set or clear a guard. A change is kept only when, on the training problems, the
new program verifies more claims, or as many with at least 5% less work; and it loses none on the validation
problems. Every proof counted as verified has been checked by the boundary.

Failures steer the proposals. Every goal the program could not prove is counted by kind (`Prover.failed`), and a
targeted insertion goes to a kind in proportion to those counts. So the moves that get tried are aimed at the
places where the program fails.

Level 2, the proposer. A proposer is a dict: weights for each kind of change, how often an insertion is targeted, and
how many candidates it suggests a round. `improve_proposer` runs short learning sessions with the current proposer
and with variants, from the same start and with the same seeds. It keeps a variant only if its sessions gained more
on the validation problems per unit of learning work. The rule that judges programs judges proposers too.

Nothing here touches the boundary directly: `check(term, proof)` is passed in, and every call is counted.
"""
import copy
import json
import random
import signal
import time

import prover as P
import tactics as T

PROPOSER = dict(weights=dict(insert=4, delete=1, swap=1, reparam=2, reguard=1), targeted=0.7, per_round=1)


class Timeout(Exception):
    pass


def _alarm(sig, frame):
    raise Timeout()


def attempt(term, program, budget, seconds, lemmas=None):
    """(proof, value, log, work) for one claim, within budget units and seconds."""
    old = signal.signal(signal.SIGALRM, _alarm)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        proof, value, log = P.prove_claim(term, work=budget, program=program, lemmas=lemmas)
    except Timeout:
        proof, value, log = None, None, [('fail', 'timeout')]
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)
    work = next((d for k, d in reversed(log) if k == 'work'), budget)
    return proof, value, log, work


def evaluate(program, problems, check, budget, seconds, lemmas=None):
    """Per problem: verified (the boundary accepted a proof with the expected value), work; and the counts of goals
    that failed by kind and of moves that succeeded."""
    rows, failed, used = [], {}, {}
    for p in problems:
        proof, value, log, work = attempt(p['term'], program, budget, seconds, lemmas)
        r = check(p['term'], proof) if proof is not None else dict(ok=False)
        ok = bool(r.get('ok')) and r.get('value') == p['expected']
        rows.append(dict(name=p.get('name', p['term'][:60]), verified=ok, work=work if ok else budget,
                         rejected=proof is not None and not r.get('ok'),
                         wrong=bool(r.get('ok')) and r.get('value') != p['expected']))
        st = next((d for k, d in reversed(log) if k == 'stats'), {})
        for d, e in ((failed, st.get('failed', {})), (used, st.get('used', {}))):
            for k, v in e.items():
                d[k] = d.get(k, 0)+v
    return dict(rows=rows, solved=sum(r['verified'] for r in rows), work=sum(r['work'] for r in rows),
                rejected=sum(r['rejected'] for r in rows), wrong=sum(r['wrong'] for r in rows), failed=failed,
                used=used)


def better(a, b):
    """a beats b: more verified, or as many with at least 5% less work."""
    return a['solved'] > b['solved'] or (a['solved'] == b['solved'] and a['work'] < 0.95*b['work'])


# ---------------------------------------------------------------- proposals

def random_move(kind, rng):
    names = [m for m, kinds in T.MOVES.items() if kind in kinds]
    m = dict(move=rng.choice(names))
    for k, choices in T.PARAMS.get(m['move'], {}).items():
        if rng.random() < 0.5:
            m.setdefault('params', {})[k] = copy.deepcopy(rng.choice(choices))
    if rng.random() < 0.3:
        m['when'] = random_guard(rng)
    return m


def random_guard(rng):
    f = rng.choice(T.FEATURES)
    if f == 'max_vars':
        return {f: rng.choice([1, 2, 3, 4])}
    if f == 'min_degree':
        return {f: rng.choice([2, 3, 4])}
    return {f: rng.choice([True, False])}


def propose(program, stats, proposer, rng):
    """(new program, what changed), or (None, why) when the change would not be valid."""
    p = copy.deepcopy(program)
    w = proposer['weights']
    op = rng.choices(list(w), weights=[w[k] for k in w])[0]
    kinds = [k for k in T.KINDS]
    if op == 'insert':
        failed = {k: v for k, v in stats.get('failed', {}).items() if k in kinds}
        if failed and rng.random() < proposer['targeted']:
            kind = rng.choices(list(failed), weights=list(failed.values()))[0]
        else:
            kind = rng.choice(kinds)
        m = random_move(kind, rng)
        moves = p.setdefault(kind, [])
        at = rng.randint(0, len(moves))
        moves.insert(at, m)
        what = f'insert {json.dumps(m, sort_keys=True)} into {kind} at {at}'
    else:
        kind = rng.choice([k for k in kinds if p.get(k)])
        moves = p[kind]
        i = rng.randrange(len(moves))
        if op == 'delete':
            if moves[i].get('commit') and len(moves) == 1:
                return None, 'the only committed move'
            what = f'delete {moves[i]["move"]} from {kind}'
            del moves[i]
        elif op == 'swap':
            if len(moves) < 2:
                return None, 'nothing to swap'
            j = min(i+1, len(moves)-1) if i+1 < len(moves) else i-1
            moves[i], moves[j] = moves[j], moves[i]
            what = f'swap {moves[j]["move"]} and {moves[i]["move"]} in {kind}'
        elif op == 'reparam':
            choices = T.PARAMS.get(moves[i]['move'])
            if not choices:
                return None, 'no parameters'
            k = rng.choice(list(choices))
            moves[i].setdefault('params', {})[k] = copy.deepcopy(rng.choice(choices[k]))
            what = f'set {moves[i]["move"]}.{k} = {moves[i]["params"][k]} in {kind}'
        else:
            if moves[i].get('when') and rng.random() < 0.5:
                moves[i].pop('when')
                what = f'clear the guard of {moves[i]["move"]} in {kind}'
            else:
                moves[i]['when'] = random_guard(rng)
                what = f'guard {moves[i]["move"]} in {kind} by {moves[i]["when"]}'
    try:
        T.check(p)
    except ValueError as e:
        return None, str(e)
    if T.text(p) == T.text(program):
        return None, 'no change'
    return p, what


# ---------------------------------------------------------------- level 1

def learn(start, train, valid, check, rounds, proposer=PROPOSER, seed=0, budget=50_000, seconds=3.0, lemmas=None,
          log=None):
    """Improve a program by proposals kept only when they help (see the module's doc). Returns the program, the
    history of kept changes, and the cost of learning (work of every evaluation, number of checks)."""
    rng = random.Random(seed)
    cost = dict(work=0, evaluations=0, checks=0)

    def counted(term, proof):
        cost['checks'] += 1
        return check(term, proof)

    def run(prog, probs):
        r = evaluate(prog, probs, counted, budget, seconds, lemmas)
        cost['work'] += r['work']
        cost['evaluations'] += 1
        return r
    cur = copy.deepcopy(start)
    best_t, best_v = run(cur, train), run(cur, valid)
    history = [dict(round=0, change='start', train=best_t['solved'], valid=best_v['solved'], work=best_t['work'])]
    tried = set()
    for k in range(1, rounds+1):
        for _ in range(proposer.get('per_round', 1)):
            cand, what = None, None
            for _ in range(20):
                cand, what = propose(cur, best_t, proposer, rng)
                if cand is not None and T.text(cand) not in tried:
                    break
                cand = None
            if cand is None:
                continue
            tried.add(T.text(cand))
            rt = run(cand, train)
            if not better(rt, best_t):
                continue
            rv = run(cand, valid)
            if rv['solved'] < best_v['solved']:
                history.append(dict(round=k, change=what, kept=False, reason='lost on validation',
                                    train=rt['solved'], valid=rv['solved']))
                continue
            cur, best_t, best_v = cand, rt, rv
            history.append(dict(round=k, change=what, kept=True, train=rt['solved'], valid=rv['solved'],
                                work=rt['work']))
            if log:
                log(f'round {k}: {what} -> train {rt["solved"]}, valid {rv["solved"]}, work {rt["work"]}')
    return dict(program=cur, history=history, cost=cost, train=best_t['solved'], valid=best_v['solved'])


# ---------------------------------------------------------------- level 2

def vary(proposer, rng):
    """A variant of a proposer: one weight doubled or halved, the targeting moved, or the batch size changed."""
    q = copy.deepcopy(proposer)
    r = rng.random()
    if r < 0.6:
        k = rng.choice(list(q['weights']))
        q['weights'][k] = max(0.25, min(16, q['weights'][k]*rng.choice([0.5, 2])))
        return q, f'weight {k} -> {q["weights"][k]}'
    if r < 0.85:
        q['targeted'] = round(min(1, max(0, q['targeted']+rng.choice([-0.3, 0.3]))), 2)
        return q, f'targeted -> {q["targeted"]}'
    q['per_round'] = max(1, min(3, q['per_round']+rng.choice([-1, 1])))
    return q, f'per_round -> {q["per_round"]}'


def session_gain(start, train, valid, check, proposer, rounds, seeds, budget, seconds, lemmas=None):
    """Mean validation gain and total learning work of short sessions with this proposer."""
    gains, work = [], 0
    for s in seeds:
        r = learn(start, train, valid, check, rounds, proposer, s, budget, seconds, lemmas)
        base = r['history'][0]
        gains.append((r['valid']-base['valid'], r['train']-base['train']))
        work += r['cost']['work']
    return sum(g for g, _ in gains)/len(gains), sum(t for _, t in gains)/len(gains), work


def improve_proposer(start, train, valid, check, variants=4, rounds=12, seeds=(1, 2), proposer=PROPOSER,
                     budget=50_000, seconds=3.0, lemmas=None, log=None):
    """Keep a proposer variant only when its short sessions gained more (validation first, then training), per unit
    of learning work, than the current proposer's, with the same seeds."""
    rng = random.Random(sum(seeds)*7919)
    cur = copy.deepcopy(proposer)
    g_cur = session_gain(start, train, valid, check, cur, rounds, seeds, budget, seconds, lemmas)
    history = [dict(change='start', proposer=copy.deepcopy(cur), gain=g_cur[:2], work=g_cur[2])]
    total = g_cur[2]
    for _ in range(variants):
        q, what = vary(cur, rng)
        g = session_gain(start, train, valid, check, q, rounds, seeds, budget, seconds, lemmas)
        total += g[2]
        keep = (g[0], g[1]) > (g_cur[0], g_cur[1]) or ((g[0], g[1]) == (g_cur[0], g_cur[1]) and g[2] < 0.9*g_cur[2])
        history.append(dict(change=what, kept=keep, gain=g[:2], work=g[2]))
        if log:
            log(f'proposer {what}: gain {g[:2]} work {g[2]} {"kept" if keep else "dropped"}')
        if keep:
            cur, g_cur = q, g
    return dict(proposer=cur, history=history, work=total)


# ---------------------------------------------------------------- online, in the hub

def initial():
    """The hub's methods state: the program in use, a candidate change on trial, the proposer, failure counts."""
    return dict(program=copy.deepcopy(T.DEFAULT), candidate=None, proposer=copy.deepcopy(PROPOSER), failed={},
                proposals=0, history=[])


OPS = {'insert': 'insert', 'delete': 'delete', 'swap': 'swap', 'set': 'reparam', 'guard': 'reguard',
       'clear': 'reguard'}
WINS, STALE = 2, 4


def duplicate(program, new):
    """Whether new only repeats a move already in the same list (an insertion that changes nothing)."""
    for k in T.KINDS:
        a, b = program.get(k, []), new.get(k, [])
        if len(b) == len(a)+1:
            texts = [json.dumps(m, sort_keys=True) for m in a]
            extra = [json.dumps(m, sort_keys=True) for m in b]
            for m in texts:
                if m in extra:
                    extra.remove(m)
            if extra and extra[0] in texts:
                return True
    return False


def online(d, trial):
    """Update the hub's methods state after one claim (prover.try_candidate's trial). A candidate is promoted after
    WINS conclusive wins with no loss, dropped at its first conclusive loss or after STALE trials; the proposer's
    weight for the kind of change behind it rises or falls with that outcome (level 2, by credit). Then, with no
    candidate, a new one is proposed from the failure counts. Returns what happened, for the record."""
    events = []
    for k, v in (trial.get('failed') or {}).items():
        if k in T.KINDS:
            d['failed'][k] = d['failed'].get(k, 0)+int(v)
    if sum(d['failed'].values()) > 400:
        d['failed'] = {k: v//2 for k, v in d['failed'].items() if v//2}
    c = d.get('candidate')
    if c is not None and trial.get('candidate'):
        cur, can = trial['current'], trial['candidate']
        c['trials'] += 1
        if can['ok'] and (not cur['ok'] or can['work'] < 0.95*cur['work']):
            c['wins'] += 1
        elif can['conclusive'] and not can['ok'] or (can['ok'] and cur['ok'] and can['work'] > 1.05*cur['work']):
            c['losses'] += 1
        w = d['proposer']['weights']
        if c['losses']:
            w[c['op']] = max(0.25, w[c['op']]*0.85)
            events.append(f"dropped: {c['what']}")
            d['candidate'] = None
        elif c['wins'] >= WINS:
            d['program'] = c['program']
            w[c['op']] = min(16, w[c['op']]*1.5)
            events.append(f"promoted: {c['what']}")
            d['candidate'] = None
        elif c['trials'] >= STALE:
            events.append(f"stale: {c['what']}")
            d['candidate'] = None
    if d.get('candidate') is None:
        rng = random.Random(d['proposals'])
        for _ in range(20):
            prog, what = propose(d['program'], dict(failed=d['failed']), d['proposer'], rng)
            if prog is not None and not duplicate(d['program'], prog):
                d['proposals'] += 1
                d['candidate'] = dict(program=prog, what=what, op=OPS[what.split()[0]], wins=0, losses=0, trials=0)
                events.append(f'proposed: {what}')
                break
    d['history'] = (d['history']+events)[-30:]
    return events


def check_state(d):
    """Validate a stored methods state."""
    if type(d) is not dict or set(d) != {'program', 'candidate', 'proposer', 'failed', 'proposals', 'history'}:
        raise ValueError('invalid methods state')
    T.check(d['program'])
    c = d['candidate']
    if c is not None:
        if type(c) is not dict or set(c) != {'program', 'what', 'op', 'wins', 'losses', 'trials'}:
            raise ValueError('invalid methods state')
        T.check(c['program'])
        if c['op'] not in PROPOSER['weights'] or not all(type(c[k]) is int for k in ('wins', 'losses', 'trials')):
            raise ValueError('invalid methods state')
    q = d['proposer']
    if type(q) is not dict or set(q) != set(PROPOSER) or set(q['weights']) != set(PROPOSER['weights']):
        raise ValueError('invalid methods state')
    if not all(type(v) in (int, float) and 0 < v <= 16 for v in q['weights'].values()):
        raise ValueError('invalid methods state')
    if type(d['failed']) is not dict or not all(k in T.KINDS and type(v) is int for k, v in d['failed'].items()):
        raise ValueError('invalid methods state')
    if type(d['history']) is not list or len(d['history']) > 30 or type(d['proposals']) is not int:
        raise ValueError('invalid methods state')
