"""Checked Boolean factor representations. Tables use argument order, never just a histogram."""
from math import prod

from hub import Witness
from invention import digest
from inquiry.spaces import require

LIMIT = 64
CONTRACT = 'local_truth_table/v1'


def identity(arity,truth):
    return digest([CONTRACT,arity,truth])


def validate(d):
    if type(d) is not dict or len(d)>LIMIT:
        raise ValueError('invalid relation library')
    for key,r in d.items():
        if (type(r) is not dict or set(r)!={'arity','truth','source','equations','uses'}
                or type(r['arity']) is not int or not 0<=r['arity']<=5
                or type(r['truth']) is not int or not 0<r['truth']<1<<(1<<r['arity'])
                or type(r['uses']) is not int or r['uses']<0
                or type(r['source']) is not str or len(r['source'])!=64
                or key!=identity(r['arity'],r['truth'])
                or type(r['equations']) is not list or len(r['equations'])>=1<<r['arity']
                or any(type(eq) is not list or len(eq)!=2 or not all(type(v) is int for v in eq)
                       or not 0<eq[0]<1<<r['arity'] or eq[1] not in (0,1) for eq in r['equations'])):
            raise ValueError('invalid relation program')


def conflict(k,truth,rows,m):
    """Check equivalence in both directions, including rejected assignments."""
    for x in range(1<<k):
        m.pay('parity_replay',1+len(rows))
        if bool(truth>>x & 1)!=all((x & mask).bit_count()%2==b for mask,b in rows):
            return x
    return None


def compile_table(k,truth,m):
    allowed = [x for x in range(1<<k) if truth>>x & 1]
    rows = []
    for mask in range(1,1<<k):
        m.pay('parity_discover',1+len(allowed))
        values = {(x & mask).bit_count()%2 for x in allowed}
        if len(values)==1:
            rows.append([mask,values.pop()])
    return rows


def count(tables,n,exchange,goal,m):
    local = {}
    factors = []
    stats = dict(learned=0,reused=0,local=0,splits=0,components=0,rejected=0)
    for axes,table,guard in tables:
        require(guard,'unexpected objective')
        truth = 0
        for x,v in table.items():
            m.pay('table_encode',1+len(x))
            if v:
                truth |= 1<<sum(b<<i for i,b in enumerate(x))
        factors.append((axes,truth))

    def equations(axes,truth):
        k = len(axes)
        m.pay('table_index',k+1)
        if (k,truth) in local:
            stats['local'] += 1
            return local[k,truth]
        key = identity(k,truth)
        proposal = exchange.knowledge.find('relation',key)
        if proposal:
            rows = exchange.knowledge.resolve(proposal)
            if conflict(k,truth,rows,m) is None:
                stats['reused'] += 1
                exchange.forms[key] = dict(exchange.state['relations'][key],uses=proposal.uses+1)
                local[k,truth] = rows
                return rows
            stats['rejected'] += 1
        rows = compile_table(k,truth,m)
        bad = conflict(k,truth,rows,m)
        if bad is None:
            m.pay('relation_name',len(rows)+1)
            exchange.forms[key] = dict(source=goal.task,arity=k,truth=truth,equations=rows,uses=0)
            stats['learned'] += 1
            local[k,truth] = rows
            return rows
        # A local contradiction defeats the affine encoding only. Splitting
        # one of these coordinates is a complete, reversible alternative.
        exchange.job.witnesses.add(Witness('expressibility',CONTRACT,(truth,bad),'represent',(goal.task,axes)))
        goal.record('counterexample',axes=list(axes),assignment=[bad>>i & 1 for i in range(k)])
        local[k,truth] = None
        return None

    def visit(variables,remaining):
        m.pay('component_plan',1+len(remaining)+len(variables))
        if any(not t for a,t in remaining):
            return 0
        remaining = [(a,t) for a,t in remaining if t!=(1<<(1<<len(a)))-1]
        if not remaining:
            return 1<<len(variables)
        groups = []
        for axes,truth in remaining:
            group = set(axes)
            m.pay('component_join',1+len(groups))
            rest = []
            for g in groups:
                if g.isdisjoint(group):
                    rest.append(g)
                else:
                    group.update(g)
            groups = rest+[group]
        if len(groups)>1:
            stats['components'] += len(groups)
            free = len(variables)-sum(map(len,groups))
            m.pay('component_split',len(groups)*len(remaining))
            return (1<<free)*prod(visit(g,[(a,t) for a,t in remaining if a[0] in g]) for g in groups)
        pivots = {}
        for axes,truth in remaining:
            rows = equations(axes,truth)
            if rows is None:
                stats['splits'] += 1
                require(stats['splits']<=48,'Boolean split limit')
                m.pay('split_choice',len(axes)*len(remaining))
                j = max(axes,key=lambda i:sum(i in a for a,_ in remaining))
                sides = [[],[]]
                for a,t in remaining:
                    if j not in a:
                        for side in sides:
                            side.append((a,t))
                        continue
                    idx = a.index(j)
                    new = a[:idx]+a[idx+1:]
                    bit = 1<<idx
                    for b,side in enumerate(sides):
                        reduced = 0
                        m.pay('condition',1<<len(new))
                        for y in range(1<<len(new)):
                            x = y%bit + b*bit + ((y>>idx)<<(idx+1))
                            reduced |= ((t>>x)&1)<<y
                        side.append((new,reduced))
                return sum(visit(variables-{j},side) for side in sides)
            for pattern,b in rows:
                m.pay('parity_bind',len(axes))
                mask = sum(1<<v for i,v in enumerate(axes) if pattern>>i & 1)
                while mask:
                    m.pay('parity_reduce')
                    bit = mask & -mask
                    if bit not in pivots:
                        pivots[bit] = mask,b
                        break
                    mask ^= pivots[bit][0]
                    b ^= pivots[bit][1]
                if not mask and b:
                    return 0
        return 1<<(len(variables)-len(pivots))

    try:
        return visit(set(range(n)),factors)
    finally:
        goal.record('relations',**stats)


def publish(state,proposals):
    d = dict(state.get('relations',{}))
    d.update(proposals)
    while len(d)>LIMIT:
        del d[min(d,key=lambda k:(d[k]['uses'],k))]
    validate(d)
    if d:
        state['relations'] = d
