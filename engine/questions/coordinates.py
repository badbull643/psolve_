"""Guarded Boolean edits. R4 handles count slices without enumerating states."""
from itertools import combinations


def validate(s):
    if type(s) is not dict or set(s)!={'bits','rules'}:
        raise ValueError('expected bits and rules')
    n, rules = s['bits'],s['rules']
    if (type(n) is not int or not 1<=n<=256 or type(rules) is not list
            or not 1<=len(rules)<=512):
        raise ValueError('invalid process size')
    for r in rules:
        if (type(r) is not dict or set(r)-{'flip','ones','zeros','count','price'}
                or type(r.get('price')) is not int or not 1<=r['price']<=10**9
                or not all(type(r.get(k)) is int and 0<=r[k]<1<<n for k in ('flip','ones','zeros'))
                or not r['flip'] or r['ones'] & r['zeros']):
            raise ValueError('invalid guarded edit')
        if 'count' in r:
            pair = r['count']
            if (type(pair) is not list or len(pair)!=2 or not all(type(x) is int for x in pair)
                    or not 0<pair[0]<1<<n or pair[0] & (r['ones']|r['zeros'])
                    or not 0<=pair[1]<=pair[0].bit_count()):
                raise ValueError('invalid or overlapping count group')


def accepts(r,x):
    group,k = r.get('count',(0,0))
    return x & r['ones']==r['ones'] and not x & r['zeros'] and (x & group).bit_count()==k


def bits(mask):
    while mask:
        b = mask & -mask
        yield b
        mask ^= b


def starts(rule,n,m):
    group,k = rule.get('count',(0,0))
    free = ((1<<n)-1) ^ (rule['ones']|rule['zeros']|group)
    for combination in combinations(bits(group),k):
        fixed = rule['ones'] | sum(combination)
        subset = free
        while True:
            m.pay('legal_start')
            yield fixed | subset
            if not subset:
                break
            subset = (subset-1)&free


def parity(row,r):
    group,k = r.get('count',(0,0))
    if row & ~(group|r['ones']|r['zeros']):
        return None
    selected = group & row
    if 0<k<group.bit_count() and selected not in (0,group):
        return None
    count = selected.bit_count() if k==group.bit_count() else k if selected==group else 0
    return ((row & r['ones']).bit_count()+count)%2


def inverse(masks,n,m):
    rows = [[mask,1<<i] for i,mask in enumerate(masks)]
    for j in range(n):
        m.pay('coordinate_pivot',n)
        k = next((i for i in range(j,n) if rows[i][0]>>j & 1),None)
        if k is None:
            return None
        rows[j],rows[k] = rows[k],rows[j]
        for i,row in enumerate(rows):
            if i!=j and row[0]>>j & 1:
                m.pay('coordinate_xor',1+n//64)
                row[0] ^= rows[j][0]
                row[1] ^= rows[j][1]
    m.pay('coordinate_transpose',n*n)
    return [sum(((x>>i)&1)<<j for j,(_,x) in enumerate(rows)) for i in range(n)]


def solve(s,m):
    validate(s)
    n = s['bits']
    groups = {}
    for i,r in enumerate(s['rules']):
        m.pay('coordinate_rule',1+n//64)
        groups.setdefault(r['flip'],[]).append(i)
    if len(groups)!=n:
        return dict(value=False,reason='need exactly one distinct mask per bit')
    dual = inverse(list(groups),n,m)
    if dual is None:
        return dict(value=False,reason='dependent masks')
    rows = []
    for i,((flip,ids),row) in enumerate(zip(groups.items(),dual)):
        m.pay('coordinate_replay',n+len(ids))
        if any((row & mask).bit_count()%2 != (i==j) for j,mask in enumerate(groups)):
            raise ValueError('dual basis check failed')
        p = parity(row,s['rules'][ids[0]])
        for j in ids:
            if p is None or parity(row,s['rules'][j])!=p:
                return dict(value=False,reason='variable start parity',row=row,rules=[ids[0],j])
        costs = {s['rules'][j]['price'] for j in ids}
        rows.append(dict(flip=flip,mask=row,offset=1-p,price=costs.pop() if len(costs)==1 else None))
    # A variable group price rules out this particular weighted clock only.
    return dict(value=True,coordinates=rows,weighted=all(x['price'] is not None for x in rows))
