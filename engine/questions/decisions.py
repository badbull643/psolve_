"""Necessary observations for finite relations. Rows have overlapping sets
of admissible replies. Failure to find a common reply is a *group* witness.
"""
from itertools import combinations
from psolve import elementary as E
from openlab.machine import VM, Fault
from invention import digest

OPS = {'+':'add', '-':'sub', '*':'mul', '<':'lt', '=':'eq'}


def validate(rows):
    if type(rows) is not list or not 1 <= len(rows) <= 128:
        raise ValueError('expected 1..128 situations')
    width = None
    for row in rows:
        if type(row) is not dict or set(row) != {'x','allow'}:
            raise ValueError('each situation needs x and allow')
        x, allow = row['x'], row['allow']
        if (type(x) is not list or not 1 <= len(x) <= 16 or
                any(type(v) is not int or v.bit_length()>96 for v in x) or
                type(allow) is not list or not 1 <= len(allow) <= 128 or
                any((type(v) is not int or v.bit_length()>512) and
                    (type(v) is not str or len(v)>128) for v in allow)):
            raise ValueError('invalid observation or reply')
        width = width or len(x)
        if width != len(x):
            raise ValueError('unequal observation widths')


def common(rows, m):
    values = set(rows[0]['allow'])
    for r in rows:
        m.pay('intersection',1+len(r['allow']))
        values.intersection_update(r['allow'])
        if not values:
            return []
    return sorted(values,key=lambda x:(str(x),type(x).__name__))


def conflict(rows, m):
    """Deletion-minimal certificate. Every sound deterministic decision tree
    must split this set somewhere, possibly after other observations."""
    ids = list(range(len(rows)))
    for i in range(len(rows)):
        smaller = [k for k in ids if k!=i]
        if smaller and not common([rows[k] for k in smaller],m):
            ids = smaller
    return ids


def feature_programs(width, elementary):
    cols = [['at','$x',i] for i in range(width)]
    yield from cols
    if elementary:
        for op in OPS:
            for x,y in combinations(cols,2):
                yield [op,x,y]


def observe(p, x, m):
    if p[0] == 'at':
        m.pay('read_coordinate')
        return x[p[2]]
    return int(E.step(OPS[p[0]],(observe(p[1],x,m),observe(p[2],x,m)),m))


def separate(rows, witness, m, elementary=True):
    """Prefer a split closing both children, then balance and cheap syntax.
    Splitting a witness alone is insufficient: score on all remaining rows.
    """
    best = None
    count = 0
    distinct = set()
    for f in feature_programs(len(rows[0]['x']),elementary):
        ys = [observe(f,r['x'],m) for r in rows]
        if len({ys[i] for i in witness}) < 2:
            continue
        for cutoff in sorted(set(ys))[1:]:
            m.pay('compare_readings',len(ys))
            mask = tuple(y<cutoff for y in ys)
            if mask in distinct or len({mask[i] for i in witness})<2:
                continue
            distinct.add(mask)
            count += 1
            branches = [[r for r,b in zip(rows,mask) if b==side] for side in (True,False)]
            closed = sum(bool(common(group,m)) for group in branches)
            score = (closed, min(map(len,branches)), int(f[0]=='at'))
            if best is None or score>best[0]:
                best = (score, ['<',f,cutoff])
            if closed==2:
                return dict(test=best[1], considered=count)
    return dict(test=best[1] if best else None, considered=count)


def verify(program, rows, m):
    for row in rows:
        answer = VM(m,16000).run(program,{'$x':row['x']})
        m.pay('decision_check',len(row['allow']))
        if answer not in row['allow']:
            raise Fault()


def decide(g, node, m):
    spec = node['spec']
    rows = spec['rows']
    validate(rows)
    choices = common(rows,m)
    if choices:
        return dict(program=['quote',choices[0]], depth=0, cases=len(rows))
    split = g.need(node,dict(kind='separate',rows=rows,elementary=spec['elementary']))
    if not split['test']:
        return dict(impossible=True, witness=split['witness'],
                    reason='identical observations require incompatible replies')
    test = split['test']
    groups = [[],[]]
    for row in rows:
        groups[0 if VM(m,2000).run(test,{'$x':row['x']}) else 1].append(row)
    branches = g.all(node,[dict(kind='decide',rows=group,elementary=spec['elementary'])
                           for group in groups])
    for part in branches:
        if part.get('impossible'):
            return dict(impossible=True,reason=part['reason'],blocked_by=digest(part))
    program = ['if',test,branches[0]['program'],branches[1]['program']]
    verify(program,rows,m)
    return dict(program=program, depth=1+max(b['depth'] for b in branches),cases=len(rows))


def dispatch(g,node,m):
    spec = node['spec']
    if spec['kind']=='separate':
        ids = conflict(spec['rows'],m)
        return dict(witness=ids, **separate(spec['rows'],ids,m,spec['elementary']))
    if spec['kind']=='decide':
        return decide(g,node,m)
    # Identical relations on different subjects share the whole subgraph.
    return g.need(node,dict(kind='decide',rows=spec['rows'],elementary=spec['elementary']))
