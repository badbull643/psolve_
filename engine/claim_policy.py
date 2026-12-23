"""Learn which move to try first on an obstruction.

A record says how expensive each move turned out to be on obstructions with the
same outline. The outline ignores coefficients, so it can recur on new problems.
Four outlines are kept, from detailed to coarse, and the most detailed one with
enough evidence decides. A policy only orders moves. It cannot settle a cell, and
the boundary proves every claim again.

Costs come from controlled reruns on a finished job: change one move, keep the
rest, compare the work. Relative cost 1 is the best run of a contest. A run that
did not finish counts as FAIL.
"""
from collections import Counter
from inquiry.spaces import UNSUPPORTED, statement
from psolve.base_objects import Arena
from psolve.universal_discovery import Exhausted, Meter
import claims

FAIL = 8.0
LIMIT = 256
ENOUGH = (1,2,3,4)              # observations needed at each level
TRIAL = 20000


def initial():
    return dict(version=1,serial=0,jobs=0,table={})


def validate(d):
    try:
        if type(d) is dict and 'library' in d:
            import claim_deep
            claim_deep.check(d['library'])
            d = {k:v for k,v in d.items() if k != 'library'}
        if type(d) is dict and 'menu' in d:
            import claim_menu
            claim_menu.check(d['menu'])
            d = {k:v for k,v in d.items() if k != 'menu'}
        if type(d) is dict and 'settle' in d:
            import claim_settle
            claim_settle.check(d['settle'])
            d = {k:v for k,v in d.items() if k != 'settle'}
        if type(d) is dict and 'amgm' in d:
            import claim_amgm
            claim_amgm.check(d['amgm'])
            d = {k:v for k,v in d.items() if k != 'amgm'}
        if type(d) is dict and 'evolved' in d:
            import claim_strategy
            claim_strategy.check(d['evolved'])
            d = {k:v for k,v in d.items() if k != 'evolved'}
        if (type(d) is not dict or set(d) != set(initial()) or d['version'] != 1 or type(d['table']) is not dict
                or len(d['table']) > LIMIT or any(type(d[k]) is not int or d[k] < 0 for k in ('serial','jobs'))):
            raise ValueError
        for key,row in d['table'].items():
            known = claims.CHOICES[key.split('|')[1]]
            if not row['moves'] or set(row) != {'serial','moves'} or type(row['serial']) is not int or not 0 <= row['serial'] <= d['serial']:
                raise ValueError
            for name,(n,total) in row['moves'].items():
                if name not in known or type(n) is not int or n < 1 \
                        or type(total) not in (int,float) or not n*.99 <= total <= n*FAIL*1.01:
                    raise ValueError
    except (ValueError,KeyError,IndexError,TypeError,AttributeError):
        raise ValueError('invalid claim policy') from None


def outline(q, sizes, m):
    """Descriptions of an obstruction, most detailed first."""
    p = q.p
    m.pay('policy_outline',1+len(p))
    if 'outline' in claims.OFF:
        # Ablation: every obstruction of a kind looks the same.
        return tuple(f'{level}|{q.kind}' for level in '3210')
    used = [i for i in range(len(sizes)) if any(e[i] for e in p)]
    powers = sorted((max(e[i] for e in p) for i in used),reverse=True)
    totals = {sum(e) for e in p}
    degree = max(totals,default=0)
    # Does exchanging some pair of variables leave the varying part alone?
    symmetric = any(all(p.get(swap(e,i,j))==c for e,c in p.items() if any(e))
                    for a,i in enumerate(used) for j in used[a+1:])
    even = all(k%2==0 for e in p for k in e)
    mixed = any(sum(k>0 for k in e) > 1 for e in p)
    count = min(len(used),3)
    kind = q.kind
    exact = '|'.join(['3',kind,str(count),','.join(map(str,powers[:4])),str(q.d),
                      f'{int(symmetric)}{int(even)}{int(mixed)}{int(len(totals)==1)}'])
    return (exact,'|'.join(['2',kind,str(count),str(min(degree,9)),f'{int(symmetric)}{int(mixed)}']),
            '|'.join(['1',kind,str(min(count,2)),str(int(mixed))]),'|'.join(['0',kind]))


def swap(e, i, j):
    e = list(e)
    e[i],e[j] = e[j],e[i]
    return tuple(e)


def ranking(d, keys, kind):
    """Moves with evidence, cheapest first, then the supplied order."""
    supplied = claims.CHOICES[kind]
    for key,enough in zip(keys,ENOUGH):
        row = d['table'].get(key)
        if row and sum(n for n,_ in row['moves'].values()) >= enough:
            seen = {name:total/n for name,(n,total) in row['moves'].items()}
            good = sorted((v,supplied.index(k),k) for k,v in seen.items() if v < FAIL/2)
            if good:
                first = [k for _,_,k in good]
                bad = [k for k,v in seen.items() if v >= FAIL/2]
                return first+[k for k in supplied if k not in first and k not in bad]+bad
    return supplied


def reader(d, override=None, *, strategy=None, hits=None):
    """Order moves: an override, then a matching strategy rule, then learned and supplied orders.

    Without an explicit strategy, use the stored one. If the store holds several
    independently searched members, follow a first move only when most of them
    choose it. hits counts which rule of an explicit strategy fired."""
    members = []
    if strategy is None:
        evolved = d.get('evolved',{})
        members = [x['strategy'] for x in evolved.get('members',[])]
        strategy = [] if members else evolved.get('strategy',[])

    def policy(q, sizes, m):
        keys = outline(q,sizes,m)
        rest = ranking(d,keys,q.kind)
        first = None
        if strategy or members:
            import claim_strategy
        if strategy:
            i = claim_strategy.match_index(strategy,q,sizes)
            if i is not None:
                first = strategy[i][2]
                if hits is not None:
                    hits[i] += 1
        elif members:
            votes = Counter(moves[0] for moves in (claim_strategy.match(s,q,sizes) for s in members) if moves)
            if votes:
                move,n = votes.most_common(1)[0]
                if 2*n > len(members):
                    first = [move]
        if first:
            rest = [*first,*(k for k in rest if k not in first)]
        if override and keys[0] in override:
            return (override[keys[0]],*(k for k in rest if k != override[keys[0]]))
        return rest
    return policy


def note(d, keys, name, relative):
    d['serial'] += 1
    for key in keys:
        row = d['table'].setdefault(key,dict(serial=0,moves={}))
        row['serial'] = d['serial']
        n,total = row['moves'].get(name,(0,0))
        if n == 64:                             # forget slowly so that old evidence can be outvoted
            n,total = 32,total/2
        row['moves'][name] = [n+1,round(total+min(FAIL,max(1.0,relative)),3)]
    while len(d['table']) > LIMIT:
        del d['table'][min(d['table'],key=lambda k:(d['table'][k]['serial'],k))]


def study(d, mission, cap):
    """Rerun a job with one move changed at a time. Charge every run, including failures."""
    m = Meter(cap)
    log = dict(contests=[],decision='idle')
    try:
        a = Arena(m)
        task = statement(a,mission)
        neutral,predicate,starts = claims.prepare(task,m)
        if starts is None:
            return dict(log,work=m.paid,ledger=dict(m.count))
        try:
            if claims.within(cap//8,m,lambda sub: claims.decisive(starts,neutral,predicate,sub)):
                return dict(log,decision='decided by a point',work=m.paid,ledger=dict(m.count))
        except Exhausted:
            pass

        def run(limit, override):
            """Work to finish and the obstructions met, or None for the work."""
            trace, before = [], m.paid
            try:
                claims.within(limit,m,lambda sub: claims.cover(
                    starts,neutral,predicate,sub,claims.by_policy(reader(d,override)),trace))
            except claims.FAILED:
                if m.paid >= m.cap:
                    raise Exhausted
                return None,trace
            return m.paid-before,trace
        limit = min(TRIAL,max(1,(cap-m.paid)//4))
        plan = {}
        best,trace = run(limit,plan)
        if best is None:
            # Learn from a proof found the slow way, if there is one.
            slow = []
            try:
                claims.within(2*limit,m,lambda sub: claims.cover(starts,neutral,predicate,sub,
                    lambda q,c,sub2,known: claims.lookahead(q,c,sub2,known,neutral,predicate),slow))
            except claims.FAILED:
                if m.paid >= m.cap:
                    raise Exhausted
                slow = []
            for _,q,name,cell in slow:
                plan.setdefault(outline(q,cell[1],m)[0],name)
            if plan:
                best,trace = run(limit,plan)
        done = set()
        for _ in range(3):
            q = next(((q,cell[1]) for _,q,_,cell in trace if outline(q,cell[1],m)[0] not in done),None)
            if q is None:
                break
            keys = outline(*q,m)
            done.add(keys[0])
            results = {}
            for name in claims.CHOICES[q[0].kind]:
                # A run that already costs twice the best one has lost.
                bound = limit if best is None else min(limit,2*best+200)
                used,seen = run(bound,{**plan,keys[0]:name})
                results[name] = used
                if used is not None and (best is None or used < best):
                    best,trace = used,seen
                    plan[keys[0]] = name
            wins = {k:v for k,v in results.items() if v is not None}
            if not wins:
                continue
            low = min(wins.values())
            for name,used in results.items():
                note(d,keys,name,FAIL if used is None else used/low)
            log['contests'].append(dict(outline=keys[0],best=min(wins,key=wins.get),work=low,finished=len(wins)))
        if log['contests']:
            d['jobs'] += 1
            log['decision'] = 'learned'
    except (Exhausted,TypeError,*UNSUPPORTED) as err:
        log['stopped'] = 'research budget' if isinstance(err,Exhausted) else str(err)[:80]
        if log['contests']:
            log['decision'] = 'learned'
    return dict(log,work=m.paid,ledger=dict(m.count))


def describe(d):
    """What the policy would do first, for each outline with enough evidence."""
    out = {}
    evolved = d.get('evolved')
    extra = {} if not evolved else dict(strategy=evolved['strategy'],pool=len(evolved['pool']),
                                        children_tried=evolved['tried']+sum(x['tried'] for x in evolved.get('members',[])),
                                        adopted=len(evolved['lineage'])+sum(len(x['lineage']) for x in evolved.get('members',[])),
                                        members=[x['strategy'] for x in evolved.get('members',[])])
    for key in sorted(d['table']):
        kind = key.split('|')[1]
        row = ranking(dict(table={key:d['table'][key]}),(key,),kind)
        if row != claims.CHOICES[kind]:
            out[key] = row[0]
    if 'library' in d:
        extra['invented_moves'] = len(d['library'])
    if 'menu' in d:
        extra['menu'] = dict(removed=d['menu']['removed'], rejected=d['menu']['rejected'], learn=d['menu']['learn'])
    if 'settle' in d:
        extra['settle'] = dict(answers={k: len(v) for k, v in d['settle']['answers'].items()},
                               tests=d['settle']['tests'])
    return dict(jobs=d['jobs'],records=len(d['table']),first_move=out,**extra)
