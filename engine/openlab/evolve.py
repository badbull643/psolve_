"""Seed-independent variation across the whole source, plus scientist-authored
successors. Run competitors blind on earlier statements. A programmer cannot
choose which edits win. The outer tournament and scoring rule are supplied.
"""
import random
import invention
from psolve.universal_discovery import Meter, Exhausted
from .machine import Fault, size, WORDS
from .lab import attempt, initial, Lab, World


def sites(t, path=()):
    yield path,t
    if type(t) is list:
        for i,x in enumerate(t):
            yield from sites(x,path+(i,))


def edit(t,path,value):
    if not path:
        return value
    i,*rest = path
    return t[:i]+[edit(t[i],rest,value)]+t[i+1:]


def vary(rng, agent, donors):
    path,sub = rng.choice(list(sites(agent)))
    # Construct new syntax anywhere, including inside a quoted rewriter.
    pool = [v for _,v in sites(rng.choice(donors))]
    pool += WORDS+['$arg','$acc','$it','$self','$n','$task','$past','probe',
                   'witnesses','induce','world','test','fit','spawn',rng.randrange(-10,21)]
    x = rng.choice(pool)
    if type(sub) is list and sub and rng.randrange(2):
        i = rng.randrange(len(sub))
        x = rng.choice([sub[i],sub[:i]+sub[i+1:],sub[:i]+[x]+sub[i:]])
    elif rng.randrange(3)==0:
        x = [rng.choice(WORDS),sub,x]
    return edit(agent,path,x)


def add(items,x,limit):
    if x in items:
        items.remove(x)
    items.insert(0,x)
    del items[limit:]


def cross_check(tasks, runs, meter):
    """Recheck survivors against the union of actual probes on *that task*.
    No guesses, edited worlds, grades or other tasks enter the pool.
    """
    for task, group in zip(tasks, runs):
        pool = {}
        for result, evidence in group:
            for i, y in evidence.get('probes', []):
                meter.pay('shared_insert')
                pool[i] = y
        if not pool:
            continue
        world = World(task['mission'], meter)
        lab = Lab(world, initial(), 0, {})
        for result, evidence in group:
            if not result['survived']:
                continue
            own = {i for i, _ in evidence['probes']}
            result['extra'] = 0
            for i, y in pool.items():
                meter.pay('shared_lookup')
                if i in own:
                    continue
                result['extra'] += 1
                try:
                    v = lab.value(evidence['program'], i)
                except Fault:
                    v = None
                if v != y:
                    result.update(survived=False, conflict=[i,v,y])
                    break


def study(data,mission,trial,children,cap, *, shared=False):
    m = Meter(cap)
    ev = trial['evidence']
    log = dict(trials=[],decision='retain')
    try:
        m.pay('open_record',len(invention.canonical(mission))+size(data['agent']))
        data['turn'] += 1
        if trial.get('check')=='pass':
            add(data['book'],ev['program'],12)
            if ev['coordinate'] not in (0,'$n'):
                add(data['memory'],ev['coordinate'],8)
        item = dict(mission=mission,witnesses=ev.get('witnesses',[]),task=ev['task'])
        add(data['history'],item,4)
        parent = data['agent']
        rng = random.Random(ev['task']+str(data['turn']))
        candidates = [(p,'spawn') for p in children]
        donors = [parent,*children,*data['pending'],*data['book']]
        for j in range(6):
            source = rng.choice(donors) if j%2 else parent
            m.pay('open_edit',size(source)+max(map(size,donors)))
            p = vary(rng,source,donors)
            try:
                size(p)
                candidates.append((p,'variation'))
            except Fault:
                pass
        candidates.extend((p,'archive') for p in data['pending'][:3])
        # Replay the latest two statements, including any misses. No memorised
        # formula, coordinate, answer or grade is available in this contest.
        tasks = data['history'][:2]
        runs = [[] for _ in tasks]
        sources = []
        ids = set()
        best, winner = None,None
        for agent,origin in [(parent,'parent'),*candidates]:
            m.pay('open_read',size(agent))
            key = invention.digest(agent)
            if key in ids:
                continue
            ids.add(key)
            if agent!=parent:
                add(data['pending'],agent,12)
            row = dict(id=key,origin=origin,results=[])
            log['trials'].append(row)
            sources.append(agent)
            for index, task in enumerate(tasks):
                bill = min(140000,m.cap-m.paid)
                if not bill:
                    raise Exhausted
                r,_ = attempt(task['mission'],initial(),bill,agent=agent)
                m.pay('open_replay',r['paid'])
                e = r['evidence']
                row['results'].append(dict(task=task['task'],work=r['paid'],
                      survived=r['status']=='candidate' and not e.get('fault'),questions=e.get('questions',0),
                      fault=e.get('fault',False)))
                if shared:
                    runs[index].append((row['results'][-1], e))
                if bill<140000 and r['paid']>=bill:
                    raise Exhausted
        if shared:
            cross_check(tasks, runs, m)
            log['shared'] = True
        for agent, row in zip(sources, log['trials']):
            origin = row['origin']
            # Pay real work above, but a fast failure cannot improve the
            # selection score. No challenger may lose a covered replay.
            results = row['results']
            old = log['trials'][0]['results']
            if origin!='parent' and (any(x['fault'] for x in results) or
                    any(a['survived'] and not b['survived'] for a,b in zip(old,results))):
                row['veto'] = True
                continue
            hits = sum(x['survived'] for x in results)
            score = (hits,-sum(x['work'] for x in results if x['survived']))
            if best is None or (hits and score>best):
                best,winner = score,agent
    except Exhausted:
        log['exhausted'] = True
    else:
        if winner!=parent:
            data['agent'] = winner
            change = dict(parent=invention.digest(parent),agent=invention.digest(winner),
                          turn=data['turn'],source=winner)
            data['lineage'].append(change)
            data['lineage'] = data['lineage'][-16:]
            log.update(decision='adopt',change=change)
    return dict(log,work=m.paid,ledger=dict(m.count))
