"""Finite exact drop laws. Fit and construct communicate through the hub.

The target is F(x) - F(y) = price on each legal edge. No assumption about
terminal values or a preferred trajectory is needed.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
import random

from hub import BObject, PluginResult, UnifiedCoordinator, Witness
from invention import digest
from psolve.universal_discovery import Exhausted
from . import coordinates, linear

ARMS = ('fixed','ranking','construction','shuffled')
CONTRACT = 'exact_drop/v1'


def spec(item):
    subject = item['subject']
    coordinates.validate(subject)
    strategy = item.get('strategy','auto')
    if strategy not in ('auto',*ARMS):
        raise ValueError('unknown clock search')
    return dict(kind='clock',subject=subject,strategy=strategy)


def activity(s,m):
    m.pay('clock_profile',len(s['rules'])*s['bits'])
    return [sum(r['flip']>>i & 1 for r in s['rules']) for i in range(s['bits'])]


def delta(mask,x,y):
    return int(x & mask==mask)-int(y & mask==mask)


def products(n,priority,m):
    order = range(n)
    degrees = range(1,n+1)
    if priority:
        m.pay('rank',n*n)
        counts,hot = priority
        order = sorted(order,key=lambda i:-hot[i])
        degrees = sorted(degrees,key=lambda k:-counts.get(k,0))
    for k in degrees:
        for cols in combinations(order,k):
            m.pay('enumerate',k)
            yield sum(1<<j for j in cols)


def extract(mu,order,m):
    """Theorem R2. Isolate a point, then remove redundant coordinates."""
    remaining = list(mu)
    chosen = []
    for i in order:
        if len(remaining)==1:
            break
        m.pay('isolate',len(remaining))
        ones = [x for x in remaining if x>>i & 1]
        if 0<len(ones)<len(remaining):
            chosen.append(i)
            remaining = ones if 2*len(ones)<=len(remaining) else [x for x in remaining if not x>>i & 1]
    mask = sum(1<<i for i in chosen)
    for i in chosen:
        smaller = mask ^ (1<<i)
        grouped = defaultdict(int)
        m.pay('minimise',len(mu))
        for x,v in mu.items():
            grouped[x & smaller] += v
        if any(grouped.values()):
            mask = smaller
    return mask


class Fit:
    name = 'fit'

    def __init__(self,scope):
        self.scope = scope
        self.edges = None
        self.inverse = []

    def extend(self,basis,ids,last,m):
        # The new feature's residual is the Schur complement. Reuse the
        # exact inverse, but recompute the pivot before admitting a column.
        m.pay('pivot_column',len(ids))
        col = [delta(basis[-1],*self.edges[i][:2]) for i in ids]
        dual = {j:Fraction(a,b) for j,a,b in last['weights']}
        pivot = linear.dot(dual,col,m)
        if not pivot:
            raise ValueError('bad repair')
        new = {i:x/pivot for i,x in dual.items()}
        for row in self.inverse:
            linear.add_scaled(row,new,-linear.dot(row,col,m),m)
        self.inverse.append(new)

    def run(self,s,arena,store,objects,m,library):
        if self.edges is None:
            self.edges = [(x,x^r['flip'],r['price']) for r in s['rules']
                          for x in coordinates.starts(r,s['bits'],m)]
        basis = [obj.term for obj in objects if obj.kind=='product' and obj.guards==self.scope]
        failures = store.query('linear_correction',CONTRACT,self.scope)
        ids = [w.payload['edge'] for w in failures]
        if len(ids)!=len(basis):
            return PluginResult('unsupported')
        if ids:
            self.extend(basis,ids,failures[-1].payload,m)
        rhs = [self.edges[i][2] for i in ids]
        coeffs = [linear.dot(row,rhs,m) for row in self.inverse]
        for idx,(x,y,cost) in enumerate(self.edges):
            m.pay('edge_replay',1+len(basis))
            if sum(v*delta(mask,x,y) for mask,v in zip(basis,coeffs))==cost:
                continue
            ids.append(idx)
            dual = {len(basis):Fraction(1)}
            for row,mask in zip(self.inverse,basis):
                linear.add_scaled(dual,row,-delta(mask,x,y),m)
            if not linear.dot(dual,rhs+[cost],m):
                raise ValueError('expected failed fit')
            mu = defaultdict(int)
            proof = []
            for j,v in dual.items():
                a,b,c = self.edges[ids[j]]
                mu[a] += v
                mu[b] -= v
                proof.append([a,b,c,*linear.pack(v)])
            mu = {a:v for a,v in mu.items() if v}
            if not mu:
                return PluginResult('done',dict(value=False,contradiction=proof))
            payload = dict(edge=idx,weights=[[j,*linear.pack(v)] for j,v in dual.items()],mass=mu)
            return PluginResult('progress',witnesses=[
                Witness('linear_correction',CONTRACT,payload,self.name,self.scope)])
        terms = [[mask,*linear.pack(v)] for mask,v in zip(basis,coeffs) if v]
        return PluginResult('done',dict(value=True,terms=terms,edges=len(self.edges)))


class Propose:
    name = 'propose'

    def __init__(self,scope,arm,priority,seed):
        self.scope,self.arm,self.priority = scope,arm,priority
        self.rng = random.Random(seed)

    def run(self,s,arena,store,objects,m,library):
        failures = store.query('linear_correction',CONTRACT,self.scope)
        if len(failures)<=len(objects):
            return PluginResult('unsupported')
        mu = failures[-1].payload['mass']
        n = s['bits']
        old = {obj.term for obj in objects}
        if self.arm in ('construction','shuffled'):
            m.pay('construct',n)
            order = sorted(range(n),key=lambda i:-self.priority[1][i])
            bound = extract(mu,order,m)
            varying = 0
            first = next(iter(mu))
            m.pay('varying',len(mu))
            for x in mu:
                varying |= x ^ first
            # R2 supplies an upper bound. Cheaper degrees must have a
            # chance first, or repairs to one witness can multiply later work.
            def guided():
                active = [i for i in order if varying>>i & 1]
                for d in range(1,bound.bit_count()+1):
                    if self.arm=='shuffled':
                        # Relabel *priorities* at this degree. Visit the rest
                        # of its grammar if the shuffled shortlist misses.
                        m.pay('shuffle',n)
                        perm = order[:]
                        self.rng.shuffle(perm)
                        mapping = dict(zip(order,perm))
                        active_order = [mapping[i] for i in active]
                        if d==bound.bit_count():
                            yield sum(1<<mapping[i] for i in order if bound>>i & 1)
                        for cols in combinations(active_order,d):
                            m.pay('enumerate',d)
                            yield sum(1<<j for j in cols)
                        for cols in combinations(perm,d):
                            if not all(i in active_order for i in cols):
                                m.pay('enumerate',d)
                                yield sum(1<<j for j in cols)
                    elif d==bound.bit_count():
                        yield bound
                    else:
                        for cols in combinations(active,d):
                            m.pay('enumerate',d)
                            yield sum(1<<j for j in cols)
            options = guided()
        else:
            options = products(n,self.priority,m)
        attempted = 0
        tested = set(old)
        for mask in options:
            m.pay('proposal')
            if mask in tested:
                continue
            tested.add(mask)
            attempted += 1
            m.pay('pairing',len(mu))
            if sum(v for x,v in mu.items() if x & mask==mask):
                return PluginResult('progress',objects=[BObject(mask,'product',m.paid,self.scope,self.name)],
                                    trace=dict(attempted=attempted))
        raise ValueError('failed to separate nonzero mass')


def search(s,arm,prior,seed,m):
    coordinates.validate(s)
    n = s['bits']
    if n>10 or arm not in ARMS:
        raise ValueError('clock search supports 1..10 bits')
    m.pay('clock_input',n+len(s['rules']))
    scope = (digest(s),)
    ranking = None
    if arm!='fixed':
        profile = activity(s,m)
        ranking = prior.get('degrees',{}),[v*prior.get('direction',0) for v in profile]
    driver = UnifiedCoordinator([Fit(scope),Propose(scope,arm,ranking,seed)])
    report = driver.solve(s,m.cap-m.paid,max_rounds=1<<n)
    for k,v in report['ledger'].items():
        m.pay(k,v)
    if report['status']!='done':
        raise Exhausted
    answer = report['value']
    answer.update(pivots=report['witnesses'],arm=arm,
                  attempted=sum(t['trace'].get('attempted',0) for t in report['log']))
    return answer


def learn(prior,s,answer,m):
    """Use only the support of independently accepted training terms."""
    hot = activity(s,m)
    for mask,_,_ in answer.get('terms',[]):
        m.pay('learn_order',len(hot))
        d = mask.bit_count()
        prior['degrees'][d] = prior['degrees'].get(d,0)+1
        prior['direction'] += len(hot)*sum(hot[i] for i in range(len(hot)) if mask>>i & 1)-d*sum(hot)


def dispatch(g,node,m):
    spec = node['spec']
    s,arm = spec['subject'],spec['strategy']
    if arm=='auto':
        a = g.need(node,dict(kind='coordinates',subject=s))
        if a['value'] and a['weighted']:
            return dict(value=True,coordinates=a['coordinates'],arm='affine')
        arm = 'construction'
    prior = dict(degrees={},direction=0)
    if arm!='fixed':
        m.pay('clock_history',len(g.nodes))
        for prev in g.nodes.values():
            if (prev['spec']['kind']=='clock' and prev['state']=='answered'
                    and prev['answer'].get('terms')):
                learn(prior,prev['spec']['subject'],prev['answer'],m)
    return search(s,arm,prior,0,m)
