"""Bounded RC workspace. Store replay inputs, never task answers or callables."""
from collections import Counter

from hub import MINIMAL, Witness
from invention import digest

TASKS = 64
EXAMPLES = 32
RULES = 16
WINDOW = 8
CHANNELS = ('shape', 'meta', 'inquiry', 'represent')
NAMES = ('step', 'position', 'frequency', 'last')


def initial():
    return dict(version=1, serial=0, tasks={}, rules={}, returns={})


def _number(x):
    return type(x) is int and x >= 0


def _digest(x):
    return type(x) is str and len(x) == 64 and all(c in '0123456789abcdef' for c in x)


def validate(d):
    try:
        if (type(d) is not dict or set(d) != set(initial()) or type(d['version']) is not int
                or d['version'] != 1 or not _number(d['serial'])
                or any(type(d[k]) is not dict for k in ('tasks','rules','returns'))
                or len(d['tasks']) > TASKS or len(d['rules']) > RULES or len(d['returns']) > 128):
            raise ValueError
        for key, rec in d['tasks'].items():
            order = rec['order']
            if (type(rec) is not dict or not _digest(key) or set(rec) != {'serial','order','examples'}
                    or not _number(rec['serial']) or rec['serial'] > d['serial']
                    or type(order) is not list or len(order) > 512
                    or not all(_number(i) for i in order) or sorted(order) != list(range(len(order)))
                    or type(rec['examples']) is not list or len(rec['examples']) > EXAMPLES):
                raise ValueError
            for row in rec['examples']:
                if type(row) is not list:
                    raise ValueError
                source, k, pos, i, need = row
                if (source not in ('projection','meta') or not all(_number(v) for v in (k,pos,i))
                        or not pos <= k < len(order) or order[pos] != i or type(need) is not bool):
                    raise ValueError
        for key, rec in d['rules'].items():
            if type(rec) is not dict or type(rec['form']) is not list:
                raise ValueError
            op, x, y = rec['form']
            if (set(rec) != {'form','task','serial','cost','transfers','last','supplied'}
                    or not _digest(rec['task']) or not _digest(rec['last'])
                    or type(rec['supplied']) is not bool or op not in ('lt','eq','le') or x not in NAMES or y not in NAMES
                    or key != digest([MINIMAL, rec['form']])
                    or not all(_number(rec[k]) for k in ('serial','cost','transfers'))
                    or rec['serial'] > d['serial']):
                raise ValueError
        for key, rows in d['returns'].items():
            if not _digest(key) or type(rows) is not list or not 1 <= len(rows) <= WINDOW:
                raise ValueError
            for row in rows:
                if type(row) is not list:
                    raise ValueError
                work, success = row
                if not _number(work) or type(success) is not bool:
                    raise ValueError
    except (ValueError, KeyError, IndexError, TypeError):
        raise ValueError('invalid hub workspace') from None


def describe(d):
    return dict(version=1, jobs=d['serial'], tasks=len(d['tasks']), rules=len(d['rules']),
                examples=sum(len(r['examples']) for r in d['tasks'].values()),
                supplied_rules=sum(r['supplied'] for r in d['rules'].values()),
                transferred_rules=sum(r['transfers'] > 0 and not r['supplied'] for r in d['rules'].values()),
                histories=len(d['returns']))


def _trim(records, limit):
    while len(records) > limit:
        del records[min(records, key=lambda k: (records[k]['serial'], k))]


def restore(d, task, job, meter):
    """Only this exact normalized statement can seed the job's store."""
    meter.pay('hub_index', 1+len(d['rules']))
    record = d['tasks'].get(task)
    if record:
        meter.pay('hub_load', 1 + len(record['order']) + len(record['examples']))
        order = tuple(record['order'])
        for source, k, p, i, needed in record['examples']:
            job.witnesses.add(Witness('projection', MINIMAL, (k,p,i,needed), source, order))
    ranked = sorted(d['rules'].values(), key=lambda r: (-r['transfers'], -r['serial'], r['form']))
    return [r['form'][:] for r in ranked]


def update(d, task, job, trials, accepted, meter, *, supplied=False):
    """Stage small deltas. A cutoff cannot install a partial record."""
    meter.pay('hub_record', 2+len(job.witnesses)+len(trials))
    serial = d['serial']+1
    tasks, rules, returns = (d[k].copy() for k in ('tasks','rules','returns'))
    rows = [w for w in job.witnesses.records() if w.kind == 'projection' and w.contract == MINIMAL]
    if rows:
        order = rows[-1].scope
        meter.pay('hub_scope', len(order))
        tasks[task] = dict(serial=serial, order=list(order),
                           examples=[[w.source, *w.payload] for w in rows if w.scope == order][:EXAMPLES])
        _trim(tasks, TASKS)
    for channel, work, won in trials:
        returns[channel] = (returns.get(channel, []) + [[work, won]])[-WINDOW:]
    while len(returns) > 128:
        del returns[min(returns)]
    promoted = None
    if accepted:
        meter.pay('hub_rule', 4)
        form = list(accepted.term)
        key = digest([MINIMAL, form])
        r = rules.get(key)
        if r is None:
            r = dict(task=task, form=form, cost=accepted.cost, transfers=0, last=task, supplied=supplied)
        elif task not in (r['task'], r['last']):
            r = dict(r, transfers=r['transfers']+1, last=task)
        rules[key] = dict(r, serial=serial)
        promoted = key
        _trim(rules, RULES)
    result = dict(version=1, serial=serial, tasks=tasks, returns=returns, rules=rules)
    validate(result)
    return result, promoted


def catalog(state):
    """Read-only links into existing stores. The native checker owns each entry."""
    d = state.get('hub', initial())
    rules = [dict(kind='projection', id=k, contract=MINIMAL, **v) for k,v in d['rules'].items()]
    for namespace in ('shape', 'research'):
        for k,r in state.get(namespace, {}).get('methods', {}).items():
            rules.append(dict(kind=namespace, id=k, task=r['source'], uses=r['uses'],
                              disabled=r['disabled'], question=r.get('question')))
    if 'vocabulary' in state:
        import vocabulary
        book = state['vocabulary']
        for name in sorted(vocabulary.available(book)):
            rules.append(dict(kind='numeric', id=name, arity=len(book['definitions'][name]['inputs'])))
    graph = state.get('questions',{}).get('nodes',{})
    links = [dict(id=k, kind=n['spec']['kind'], state=n['state'], needs=n['needs'])
             for k,n in graph.items() if n['root']]
    # Keep evidence in its owning node. Expose a link and contract so an
    # obstruction on a finite sample cannot silently become an exact rule.
    certificates = []
    for key, node in graph.items():
        if node['state'] != 'answered':
            continue
        kind, answer = node['spec']['kind'], node['answer']
        if kind == 'purchase' and not answer['ok']:
            certificates.append(dict(id=key,contract=node['spec']['contract'],cut=answer['cut']))
        elif kind in ('repair','clock','coordinates','independent'):
            certificates.append(dict(id=key,contract=node['spec'].get('contract',kind),value=answer['value']))
        elif kind == 'stability' and 'passes' in answer:
            n = sum(len(group) for step in answer['passes'] for group in step['deletions'])
            certificates.append(dict(id=key, contract='updateability', deletions=n,
                                     repairs=len(answer['additions']), feasible=answer['value']))
        elif kind == 'challenge':
            certificates.append(dict(id=key, contract='sampled_prediction', outcome=answer['outcome']))
        elif kind == 'decide' and answer.get('impossible') and 'witness' in answer:
            certificates.append(dict(id=key, contract='action_choice', conflict=answer['witness']))
    from method_index import Knowledge
    methods = [method.describe() for method in Knowledge(state).methods()]
    return dict(summary=describe(d), rules=rules, questions=links, witnesses=d['tasks'],
                methods=methods,
                certificates=certificates,
                question_states=dict(Counter(n['state'] for n in graph.values())))
