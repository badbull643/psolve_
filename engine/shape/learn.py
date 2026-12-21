"""Question queue, synthesis, prospective comparisons and deployment.

All competitors must prove a cover on the original statement. Their parentage
is independent of the mathematical methods available during normal solving.
"""
from collections import deque
import invention
from openlab.machine import Fault, size
from psolve.universal_discovery import Meter, Exhausted
from . import kernel
from .programs import DIRECT, SEED, proposals, rewrite

LIMIT = 32
TRIAL = 18000


def initial():
    return dict(version=1, serial=0, pending={}, methods={}, generator=SEED,
                nominee=None, lineage=[], generation=0)


def check(d):
    try:
        if set(d) != set(initial()) or d['version'] != 1:
            raise ValueError
        size(d['generator'])
        if d['nominee']:
            size(d['nominee']['program'])
        if max(len(d[k]) for k in ('pending','methods','lineage')) > LIMIT:
            raise ValueError
        for key, item in d['methods'].items():
            size(item['program'])
            if key != invention.digest(item['program']):
                raise ValueError
        for job in d['pending'].values():
            if not isinstance(job['mission'], dict):
                raise ValueError
    except (KeyError, TypeError, Fault, ValueError):
        raise ValueError('invalid shape inventory') from None


def enqueue(d, mission, evidence):
    key = evidence['task']
    if key in d['pending']:
        return
    if len(d['pending']) == LIMIT:
        del d['pending'][min(d['pending'], key=lambda k: d['pending'][k]['serial'])]
    d['serial'] += 1
    d['pending'][key] = dict(mission=mission, attempts=0, serial=d['serial'],
                            question=evidence['obstructions'], generation=-1)


def run(mission, d, cap, mode, *, prepared=None):
    """Inspect once with the seed. Compare at most four relevant specialists."""
    direct = mode == 'direct'
    trial = kernel.attempt(mission, DIRECT, cap, prepared=prepared)
    ev = trial['evidence']
    ev['method'] = 'direct' if direct else 'seed'
    if direct or trial['status']=='candidate' or not ev['obstructions']:
        return trial
    left = cap-trial['paid']
    if left < 1:
        return trial
    choices = [(k, x) for k, x in d['methods'].items()
               if not x['disabled'] and any(op in x['scope'] for op in ev['obstructions'])]
    # A later question policy gets the first trial only on the structure
    # for which it completed a cover. Other specialists remain fallbacks.
    q=ev['questions'][0]
    def rank(pair):
        key,item=pair
        generation=(item.get('question_generation',0)
                    if item.get('trigger')==[q['op'],q['degree']] else 0)
        return -generation,-item['uses'],-item['serial'],key
    choices.sort(key=rank)
    tried = []
    for key, item in choices[:4]:
        if left <= 0:
            break
        r = kernel.attempt(mission,item['program'],min(left, max(TRIAL, cap//4)), prepared=prepared)
        left -= r['paid']
        tried.append(dict(method=key, work=r['paid'], status=r['status']))
        if r['status']=='candidate':
            r['evidence'].update(method=key, novel=ev['task']!=item['source'],
                                 source=item['source'], generation=item['generation'])
            r['ledger']['shape_previous'] = cap-left-r['paid']
            trial = r
            break
        trial['ledger']['shape_reject'] = trial['ledger'].get('shape_reject',0)+r['paid']
    trial['evidence']['tried'] = tried
    trial['paid'] = cap-left
    return trial


def search(mission, source, key, cap, methods=None):
    """Build a policy one unresolved operation at a time. A partial plan
    earns another expansion only when it exposes a new question."""
    m = Meter(cap)
    events = []
    todo = deque([(0, [], None)])
    seen = set()
    out = dict(generator=invention.digest(source), trials=events, status='deferred')
    try:
        while todo and len(events) < 36:
            policy, path, donor = todo.popleft()
            m.pay('shape_index', size(policy))
            token = invention.digest(policy)
            if token in seen:
                continue
            seen.add(token)
            trial = kernel.attempt(mission,policy,min(TRIAL,cap-m.paid))
            m.pay('shape_experiment',trial['paid'])
            ev = trial['evidence']
            events.append(dict(program=token, work=trial['paid'], cells=ev['cells'],
                               status=trial.get('reason','complete'), residuals=ev['obstructions']))
            if ev.get('task') != key:
                break
            if trial['status']=='candidate':
                if path:
                    out.update(status='certified', program=policy, path=path, donor=donor)
                elif donor:
                    out.update(status='covered', method=donor)
                break
            if not ev['obstructions'] or len(path)>=4:
                continue
            problem = ev['obstructions'][-1]
            if any(s['op']==problem for s in path) or (donor and problem in methods[donor]['scope']):
                continue
            # Reuse named strategies as terminals, even after a partial
            # failure. A new dispatch arm may complete the old strategy.
            if not policy and methods:
                m.pay('shape_donors',len(methods))
                useful = [(k,x) for k,x in methods.items()
                          if not x['disabled'] and problem in x['scope']]
                useful.sort(key=lambda pair: -pair[1]['uses'])
                todo.extend((x['program'],[],k) for k,x in useful[:2])
            children = proposals(source,problem,policy,m)
            batch = [(p,path+[dict(op=problem,action=p[2])],donor) for p in children]
            if policy:
                todo.extendleft(reversed(batch))
            else:
                todo.extend(batch)
    except (Exhausted, Fault) as exc:
        out['status'] = 'budget' if isinstance(exc,Exhausted) else 'fault'
    return dict(out, work=m.paid, ledger=dict(m.count))


def study(d, budget, fixed=False):
    """Compare searches with identical method libraries and caps. Only a strictly better result
    on a later, distinct task may replace the deployed generator."""
    m = Meter(budget)
    log = dict(decision='wait')
    try:
        m.pay('shape_schedule',len(d['pending']))
        eligible = [(k,j) for k,j in d['pending'].items()
                    if j['generation'] != d['generation'] or budget > j.get('budget',0)]
        if not eligible:
            return dict(log, work=m.paid, ledger=dict(m.count))
        key, job = min(eligible, key=lambda pair: (pair[1]['attempts'], pair[1]['serial']))
        log.update(task=key, decision='defer')
        nominee = None if fixed else d['nominee']
        compare = nominee and key != nominee['source']
        m.pay('shape_read',len(invention.canonical(job['mission'])))
        allot = min(120000,(budget-m.paid)//(2 if compare else 1))
        job.update(generation=d['generation'], budget=budget, attempts=job['attempts']+1)
        parent = SEED if fixed else d['generator']
        winner = log['incumbent'] = search(job['mission'],parent,key,allot,d['methods'])
        m.pay('shape_research',winner['work'])
        if winner['status']=='covered':
            del d['pending'][key]
            log.update(decision='covered',method=winner['method'])
        elif compare:
            new = log['challenger'] = search(job['mission'],nominee['program'],key,allot,d['methods'])
            m.pay('shape_comparison',new['work'])
            if new['status']=='certified' and (winner['status']!='certified' or new['work']<winner['work']):
                d['generation'] += 1
                d['generator'] = nominee['program']
                log['adopt'] = dict(generation=d['generation'], parent=winner['generator'],
                                    child=new['generator'], source=nominee['source'], validation=key,
                                    previous=winner['work'], current=new['work'])
                d['lineage'] = (d['lineage']+[log['adopt']])[-LIMIT:]
                winner = new
            if winner['status']=='certified':
                d['nominee'] = None
        if winner['status']=='certified':
            program = winner['program']
            name = invention.digest(program)
            del d['pending'][key]
            if name not in d['methods']:
                donor = winner['donor']
                scope = [x['op'] for x in winner['path']]
                if donor:
                    scope += d['methods'][donor]['scope']
                if len(d['methods']) == LIMIT:
                    del d['methods'][min(d['methods'],key=lambda k: (d['methods'][k]['uses'],
                                                                    d['methods'][k]['serial']))]
                d['methods'][name] = dict(program=program, source=key, scope=scope, donor=donor,
                                          serial=job['serial'], uses=0, disabled=False,
                                          generator=winner['generator'], generation=d['generation'])
            log.update(decision='certified',method=name)
            if not fixed:
                source = d['generator']
                for step in winner['path']:
                    if proposals(source,step['op'],0,m)[0][2] == step['action']:
                        continue
                    candidate = rewrite(source,step['op'],step['action'],m)
                    if size(candidate) <= 720:
                        source = candidate
                if source != d['generator']:
                    d['nominee'] = dict(program=source,source=key)
                    log['nominate'] = invention.digest(source)
    except (Exhausted,Fault):
        log['interrupted'] = True
    return dict(log, work=m.paid, ledger=dict(m.count))
