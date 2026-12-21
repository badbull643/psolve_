"""Budgeted meta-program application. All changes are proposals to the same exact VM."""
from psolve import base_objects as B
from psolve.universal_discovery import Meter, Exhausted
from inquiry import lab
from inquiry.spaces import statement, require, UNSUPPORTED
from .check import Task
from .program import World, generate, validate, objective
from .induce import initial, train


def supplied(a, mode):
    # A strong conventional control. Greedily minimise the immediate table size.
    q = a.call('index')
    if mode == 'greedy':
        q = a.call('volume', a.call('cover',a.call('touch',a.call('here'))))
    return a.call('hypothesis', q)


def _read_examples(task, order, m):
    """Two cuts around the last read of a coordinate with a pending use."""
    m.pay('read_examples', len(order) + sum(map(len, task.scopes)))
    pos = {i: k for k, i in enumerate(order)}
    last = pos.copy()
    for scope in task.scopes:
        end = max(pos[i] for i in scope)
        for i in scope:
            last[i] = max(last[i], end)
    for i in order:
        if last[i] > pos[i]:
            return [(last[i]-1, pos[i], i, True), (last[i], pos[i], i, False)]
    return []


def attempt(mission, knowledge, cap, mode, *, read_examples=False, prepared=None):
    m = Meter(cap)
    a = B.Arena(m)
    ev = dict(experiments=[])
    out = dict(name='meta', status='no_candidate', evidence=ev)
    try:
        if prepared is None:
            tree = statement(a,mission)
        else:
            m.pay('meta_input')
            tree, key = prepared
        task = Task(tree,m)
        world = World.create(task)
        ev['task'] = lab.identity(a,tree) if prepared is None else key
        if mode == 'rebuild':
            knowledge = initial()
            study = train(knowledge,mission,ev['task'],cap//2)
            m.pay('local_study',study['work'])
            ev['local'] = study
        wire = knowledge['policy' if mode=='static' else 'generator']
        if mode in ('fixed','greedy') or not wire:
            p = supplied(a,mode)
            ev['origin'] = 'supplied'
        else:
            p = a.unpack(wire)
            validate(p)
            ev['origin'] = 'local' if mode=='rebuild' else 'acquired'
            ev['new_task'] = ev['task'] not in knowledge['history']
        ev['program'] = B.show(p)
        question, order, trace = generate(a,p,world,ev['experiments'])
        ev.update(question=B.show(question), order=order, predicted=objective(trace,m))
        if read_examples and task.op == 'term/count':
            ev['read_examples'] = _read_examples(task, order, m)
        require(max(z[0] for z in trace) < cap-m.paid,'projection exceeds solve cap')
        answer, certificate = task.execute(order,m)
        ev['contractions'] = certificate
        out.update(status='candidate',answer=answer,kind='computed')
    except (Exhausted,*UNSUPPORTED) as err:
        out['reason'] = 'meta budget' if isinstance(err,Exhausted) else str(err)[:160]
    return dict(out, paid=m.paid, ledger=dict(m.count))
