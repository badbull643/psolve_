"""Theorem 24. Minimum-cost availability under four distinct contracts."""
from itertools import product

from hub import Witness, WitnessStore
from invention import digest
from . import decisions, linear, stability

CONTRACTS = ('updateability','action_choice','linear_correction','expressibility')


def require(ok):
    if not ok:
        raise ValueError('invalid finite repair catalogue')


def ints(row, n, limit):
    return type(row) is list and len(row)==n and all(type(x) is int and abs(x)<=limit for x in row)


def spec(item):
    s, c, prices = item['subject'], item.get('contract'), item.get('prices')
    require(type(s) is dict and c in CONTRACTS and type(prices) is list and 1<=len(prices)<=16
            and ints(prices,len(prices),10**9) and min(prices)>=0)
    require(set(s)=={'base','options',dict(updateability='actions',action_choice='allow',
                                          linear_correction='target',expressibility='target')[c]})
    base, opts = s['base'],s['options']
    require(type(base) is list and len(base)<=32 and type(opts) is list and len(opts)==len(prices))
    cols = base+opts
    if c=='updateability':
        require(base)
        stability.validate(dict(features=cols,actions=s['actions'],mandatory=[]))
    elif c=='action_choice':
        allow = s['allow']
        require(type(allow) is list and len(cols)<=16 and all(ints(x,len(allow),2**95) for x in cols))
        decisions.validate([dict(x=[0],allow=a) for a in allow])
    elif c=='linear_correction':
        target = s['target']
        require(type(target) is list and 1<=len(target)<=128 and
                all(ints(x,len(target),10**9) for x in cols+[target]))
    else:
        # Boolean operations as full truth tables. The required operation
        # can use variables, composition and any available primitive.
        require(type(s['target']) is list and len(s['target']) in (2,4,8))
        for t in cols+[s['target']]:
            require(type(t) is list and len(t) in (2,4,8) and ints(t,len(t),1) and min(t)>=0)
    return dict(kind='repair',contract=c,subject=s,prices=prices)


def action(cols, allow, m):
    groups = {}
    rows = []
    for i,a in enumerate(allow):
        m.pay('action_read',1+len(cols))
        code = tuple(f[i] for f in cols)
        groups.setdefault(code,[]).append(i)
        rows.append(dict(x=list(code) or [0],allow=a))
    for ids in groups.values():
        sub = [rows[i] for i in ids]
        if not decisions.common(sub,m):
            return rows,[ids[i] for i in decisions.conflict(sub,m)]
    return rows,None


def compositions(table, relation, m):
    arity = len(table).bit_length()-1
    for args in product(relation,repeat=arity):
        m.pay('relation_compose', 1+arity*len(args[0]))
        yield tuple(table[sum(b<<i for i,b in enumerate(reversed(bits)))] for bits in zip(*args)), args


def expression(cols, target, m):
    n = len(target).bit_length()-1
    known = {tuple(bits[i] for bits in product((0,1),repeat=n)):['input',i] for i in range(n)}
    while tuple(target) not in known:
        old = len(known)
        for i,table in enumerate(cols):
            for out,args in compositions(table,tuple(known),m):
                if out not in known:
                    known[out] = ['apply',i,[list(x) for x in args]]
                if out==tuple(target):
                    break
            if tuple(target) in known:
                break
        if old==len(known):
            return None,tuple(known)
    return [[list(k),v] for k,v in known.items()],None


def check(g,node,m):
    r = node['spec']
    s, c, ids = r['subject'],r['contract'],r['chosen']
    opts = s['options']
    cols = s['base'] + [opts[i] for i in ids]
    if c=='linear_correction':
        solution,dual = linear.fit(cols,s['target'],m)
        if dual is None:
            return dict(ok=True,coefficients=[linear.pack(solution.get(i,0)) for i in range(len(cols))])
        evidence = dict(dual=[[i,*linear.pack(x)] for i,x in dual.items()])
        def separates(t):
            return bool(linear.dot(dual,t,m))
    elif c=='action_choice':
        rows, conflict = action(cols,s['allow'],m)
        if conflict is None:
            policy = g.need(node,dict(kind='decide',rows=rows,elementary=True))
            decisions.verify(policy['program'],rows,m)
            return dict(ok=True,policy=policy)
        evidence = dict(group=conflict)
        def separates(t):
            m.pay('group_split',len(conflict))
            return len({t[i] for i in conflict})>1
    elif c=='updateability':
        subject = dict(features=cols,mandatory=list(range(len(s['base']))),actions=s['actions'])
        proof = g.need(node,dict(kind='stability',subject=subject,repairs=0))
        if proof['value']:
            return dict(ok=True,survivors=proof['survivors'])
        # A repair must break SOME equality in the deletion derivation.
        # Any one arbitrarily chosen pair alone would be unsound.
        trace = proof['passes'][0]['deletions']
        pairs = sorted({tuple(w['pair']) for group in trace for w in group})
        evidence = dict(pairs=[list(p) for p in pairs])
        def separates(t):
            m.pay('trace_split',len(pairs))
            return any(t[x]!=t[y] for x,y in pairs)
    else:
        program, rel = expression(cols,s['target'],m)
        if rel is None:
            return dict(ok=True,derivation=program)
        evidence = dict(relation=[list(x) for x in rel])
        def separates(t):
            return any(out not in rel for out,args in compositions(t,rel,m))
    cut = [i for i,t in enumerate(opts) if i not in ids and separates(t)]
    return dict(ok=False,cut=cut,evidence=evidence)


def minimum(prices, cuts, m):
    """Exact branch and bound. Reconsider all previous choices at each failure."""
    best = None
    seen = set()
    def visit(mask,cost):
        nonlocal best
        m.pay('purchase_node',1+len(cuts))
        if mask in seen or (best and cost>best[0]):
            return
        seen.add(mask)
        unmet = min((k for k in cuts if not k & mask),key=int.bit_count,default=None)
        if unmet is None:
            item = cost,mask.bit_count(),mask
            if best is None or item<best:
                best = item
            return
        for i in sorted(range(len(prices)),key=prices.__getitem__):
            if unmet & (1<<i):
                visit(mask|(1<<i),cost+prices[i])
    visit(0,0)
    return best


def dispatch(g,node,m):
    if node['spec']['kind']=='purchase':
        return check(g,node,m)
    s = node['spec']
    c,prices = s['contract'],s['prices']
    base = dict(kind='purchase',subject=s['subject'],contract=c)
    scope = (digest(base),)
    store = WitnessStore()
    # Queries for the same catalogue share verified subproblems even when
    # their price schedules differ. Do not mix column orders or contracts.
    m.pay('cut_index',1+len(g.nodes))
    for key,other in list(g.nodes.items()):
        r = other['spec']
        if (r['kind']=='purchase' and r['contract']==c and other['state']=='answered'
                and not other['answer']['ok'] and r['subject']==s['subject']):
            cut = tuple(other['answer']['cut'])
            if store.add(Witness('purchase',c,cut,key,scope)):
                g.need(node,r)
    ws = store.query('purchase',c,scope)
    cuts = [sum(1<<i for i in w.payload) for w in ws]
    best = minimum(prices,cuts,m)
    if not best:
        return dict(value=False,reason='catalogue insufficient',cuts=len(cuts))
    cost,_,mask = best
    ids = [i for i in range(len(prices)) if mask & (1<<i)]
    proof = g.need(node,dict(base,chosen=ids))
    if not proof['ok']:
        raise ValueError('inconsistent purchase certificate')
    return dict(value=True,cost=cost,chosen=ids,cuts=len(cuts),certificate=proof)
