"""Persistent unanswered questions, CP84 conjectures and certificate-gated reuse."""
from fractions import Fraction
import hashlib
import json

import invention
from psolve import base_objects as B, b_laboratory as L
from psolve.b_inquiry import Inquiry
from psolve.universal_discovery import Exhausted, Meter

from .spaces import UNSUPPORTED, require, questions, statement, Join, Placement
from .certify import EXECUTE, row
from .prefix import Prefix, verify, telescope

EXECUTE[Prefix] = telescope

LIMIT = 32
MAX_TRIAL = 180_000


def initial():
    return dict(version=1, methods={}, pending={}, lineage=None, serial=0)


def identity(a, tree):
    return hashlib.sha256(json.dumps(a.pack(tree), sort_keys=True).encode()).hexdigest()


def label(item):
    return 'model_' + invention.digest([item[k] for k in ('space', 'direction', 'program')])[:24]


def sane(p, arity, depth=0):
    if depth > 12:
        return False
    if p.op in ('lab/read', 'lab/constant'):
        x, = p.args
        return type(x.atom) is int and (0 <= x.atom < arity if p.op == 'lab/read' else x.atom in (1, 2))
    return p.op in L.OPS and len(p.args) == 2 and all(sane(c, arity, depth+1) for c in p.args)


def validate(data):
    if data['version'] != 1 or max(len(data['pending']), len(data['methods'])) > LIMIT:
        raise ValueError('invalid laboratory state')
    a = B.Arena()
    for key, item in data['methods'].items():
        if (key != label(item) or item['space'] not in (Join.name, Placement.name, Prefix.name)
                or item['direction'] not in (0, 1) or not sane(a.unpack(item['program']), 16)):
            raise ValueError('invalid proposal')
    if data['lineage']:
        Inquiry.restore(a, Meter(MAX_TRIAL), data['lineage'])


def enqueue(data, mission, report):
    key = report['task_digest']
    pending = data['pending']
    if key not in pending:
        if len(pending) >= LIMIT:
            del pending[min(pending, key=lambda k: pending[k]['serial'])]
        data['serial'] += 1
        # Only the statement enters research. The caller's reference, response
        # and record name cannot become hypothesis terminals.
        pending[key] = dict(mission=mission, serial=data['serial'], attempts=0,
                            cost=report['paid'], reason=report.get('reason', '')[:240])
    return key


def induce(space, direction, data, source, events, flat=False):
    a, m = space.a, space.m
    rows = list(space.probes(direction))
    before = data['lineage']
    lab = Inquiry.restore(a, m, before) if before and not flat else Inquiry(a, m, 'full')
    # CP84's conjecture routine actively splits observational equivalence
    # classes on counterexamples, using prior models as new grammar atoms.
    events.append(dict(action='experiment', space=space.name, rows=len(rows), direction=direction))
    challenge = list(space.probes(direction, challenge=True))
    for _ in range(6):
        candidate = lab.conjecture(rows)
        require(candidate is not None, 'no conjecture')
        p, rule, parent, _, rejected = candidate
        require(sane(p, len(rows[0])-1), 'unsafe proposal')
        item = dict(program=a.pack(p), space=space.name, direction=direction,
                    scope=space.scope, source=source, uses=0, disabled=False)
        key = label(item)
        events.append(dict(action='nominate', method=key, expression=B.show(p),
                           counterexamples=len(rejected),
                           example=[str(v) for v in rejected[0]['row']] if rejected else None,
                           parent=B.show(parent) if parent else None))
        # Ask CP84 which intervention is most likely to separate hypotheses.
        # A failed challenge becomes a new basis row, never a positive fact.
        site = lab.inspect(p, [obs[:-1] for obs in challenge])
        first = a.value(site.args[0])
        for obs in sorted(challenge, key=lambda r: r[:-1] != first):
            try:
                if L.run(m, p, obs[:-1]) == obs[-1]:
                    continue
            except UNSUPPORTED:
                pass
            events.append(dict(action='refute', method=key, row=list(map(str, obs))))
            rows.insert(0, obs)
            challenge.remove(obs)
            break
        else:
            break
    else:
        require(False, 'challenge limit')
    if isinstance(space, Prefix):
        verify(space, p)
    if isinstance(space, Join):
        for y in (space.start, space.stop):
            row(space, p, y)
    # Successful challenges permit trials only. Never use an observation
    # or an empirical promotion in place of a certificate on the actual task.
    require(key not in data['methods'], 'duplicate definition')
    require(len(data['methods']) < LIMIT, 'library full')
    nodes = set()
    def collect(t):
        if t not in nodes:
            m.pay('dependency')
            nodes.add(t)
            for c in t.args:
                collect(c)
    collect(p)
    item['components'] = [k for k, old in data['methods'].items()
                          if not flat and a.unpack(old['program']) in nodes-{p}]
    if not flat:
        lab.learn(p, rule)
        lab.generation += 1
        data['lineage'] = lab.snapshot()
    data['methods'][key] = item
    events.append(dict(action='promote', method=key, challenges=len(challenge),
                       selectors=len(lab.rules)-1, components=item['components']))
    return key


def study(data, budget, flat=False):
    """One transaction-safe research slice. Keep failures resumable after restart."""
    m = Meter(min(MAX_TRIAL, budget))
    events = []
    source = None
    alternatives = 1
    try:
        todo = data['pending']
        if todo and budget:
            m.pay('schedule', len(todo))
            eligible = [k for k, job in todo.items() if job.get('generation') != len(data['methods'])
                        or job.get('retry_at', MAX_TRIAL+1) <= m.cap]
            if not eligible:
                return dict(source=None, work=m.paid, ledger=dict(m.count), events=[dict(action='wait')])
            source = min(eligible, key=lambda k: (todo[k]['attempts'], -todo[k]['cost'], todo[k]['serial']))
            job = todo[source]
            job['attempts'] += 1
            a = B.Arena(m)
            tree = statement(a, job['mission'])
            require(source == identity(a, tree), 'question identity changed')
            spaces = list(questions(a, tree))
            require(spaces, 'no experiment language for this structure')
            options = [(s, d) for s in spaces for d in s.directions]
            alternatives = len(options)
            space, direction = options[(job['attempts']-1) % len(options)]
            induce(space, direction, data, source, events, flat)
            del todo[source]
    except (Exhausted, *UNSUPPORTED) as exc:
        why = 'research budget' if isinstance(exc, Exhausted) else str(exc)[:140]
        events.append(dict(action='defer', reason=why))
        if source:
            job['last'] = why
            if job['attempts'] % alternatives == 0:
                job.update(generation=len(data['methods']),
                           retry_at=m.cap+1 if isinstance(exc, Exhausted) else MAX_TRIAL+1)
    return dict(source=source, work=m.paid, ledger=dict(m.count), events=events)


def attempt(mission, data, cap, fresh=False):
    """An optional prelude to RC1, billed against the same solve ceiling."""
    m = Meter(cap)
    a = B.Arena(m)
    trail = []
    out = dict(name='inquiry', status='no_candidate', evidence=dict(trials=trail))
    try:
        tree = statement(a, mission)
        digest = identity(a, tree)
        for space in questions(a, tree):
            if fresh:
                data = initial()
                induce(space, space.directions[0], data, digest, trail)
            methods = data['methods']
            m.pay('index', len(methods))
            keys = [k for k, v in methods.items() if v['space'] == space.name and not v['disabled']]
            keys.sort(key=lambda k: (methods[k]['scope'] != space.scope, -methods[k]['uses'], k))
            for key in keys:
                item = methods[key]
                try:
                    p = a.unpack(item['program'])
                    answer, proof = EXECUTE[type(space)](space, p, item['direction'])
                    if isinstance(answer, Fraction) and answer.denominator == 1:
                        answer = int(answer)
                    require(type(answer) in (bool, int), 'non-scalar')
                except UNSUPPORTED as exc:
                    trail.append(dict(method=key, reason=str(exc)[:120]))
                    continue
                out.update(status='candidate', answer=answer, kind='computed')
                out['evidence'].update(method=key, source=item['source'], task=digest, proof=proof,
                                       novel=digest != item['source'], fresh=fresh)
                break
            if out['status'] == 'candidate':
                break
    except (Exhausted, *UNSUPPORTED) as exc:
        out['reason'] = 'solve budget' if isinstance(exc, Exhausted) else str(exc)[:140]
    if out['status'] != 'candidate':
        out.setdefault('reason', 'no certified proposal')
    return dict(out, paid=m.paid, ledger=dict(m.count))
