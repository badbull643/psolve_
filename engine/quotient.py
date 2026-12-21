"""Checked grouping of finite alphabets, with optional OpenLab label proposals."""
from collections import Counter
from math import prod
from dataclasses import dataclass

from hub import Witness
from inquiry.spaces import require, UNSUPPORTED
from invention import digest
from meta.check import Task
from meta.program import World
from openlab import lab
from openlab.machine import VM, Fault, size
from openlab.seed import request
from psolve.universal_discovery import Exhausted, Meter

CONTRACT = 'ordered_factors/v1'
ROOTS = ('term/count','term/total','term/minimum','term/maximum','term/exists')
DOMAINS = ('term/dom_sequences','term/dom_tuples')


def applicable(tree):
    if tree.op not in ROOTS or tree.args[1].op not in DOMAINS:
        return False
    def literal(node):
        negative = node.op=='term/neg'
        t = node.args[0] if negative else node
        if t.op=='term/const' and type(t.args[0].atom) is int:
            return -t.args[0].atom if negative else t.args[0].atom
    product = tree.args[1]
    if len(product.args)>64:
        return False
    for d in product.args[:1] if product.op=='term/dom_sequences' else product.args:
        if d.op=='term/dom_integers' and len(d.args)==2:
            lo,hi = map(literal,d.args)
            if lo is not None and hi is not None and 4<=hi-lo+1<=32:
                return True
    return False


def validate(book):
    """No executable operations beyond bounded arithmetic in stored labels."""
    def valid(p):
        return (type(p) is int or p=='$n' or
                (type(p) is list and len(p)==3 and p[0] in ('+','-','*','//','%')
                 and valid(p[1]) and valid(p[2])))
    def natural(x):
        return type(x) is int and x>=0
    try:
        if type(book) is not dict or len(book)>len(ROOTS)*len(DOMAINS):
            raise ValueError
        for key,row in book.items():
            if (type(row) is not dict or set(row)!={'root','domain','program','source','uses','window','skips'}
                    or row['root'] not in ROOTS or row['domain'] not in DOMAINS
                    or key!=digest([CONTRACT,row['root'],row['domain']])
                    or type(row['window']) is not list or len(row['window'])>8
                    or not natural(row['skips']) or not natural(row['uses'])
                    or any(type(pair) is not list or len(pair)!=2 or not all(map(natural,pair))
                           for pair in row['window'])):
                raise ValueError
            if row['program'] is not None:
                size(row['program'],128)
                if (not valid(row['program']) or type(row['source']) is not str
                        or len(row['source'])!=64 or any(c not in '0123456789abcdef' for c in row['source'])):
                    raise ValueError
            elif row['source'] is not None or row['uses']:
                raise ValueError
    except (Fault,ValueError,TypeError,KeyError,RecursionError):
        raise ValueError('invalid quotient catalogue') from None


def labels(seq):
    index = {}
    return [index.setdefault(x,len(index)) for x in seq]


def profile(domains,factors,m):
    """Each signature keeps factor, argument position and other arguments fixed.

    Task.table visits every row in lexicographic product order. Filtering this
    sequence by one argument leaves identical context order for all its values.
    """
    profiles = [{x:[] for x in d} for d in domains]
    m.pay('profile_init',sum(map(len,domains)))
    for axes,table in factors:
        for inputs,v in table.items():
            m.pay('profile_row',1+len(axes))
            for i,x in zip(axes,inputs):
                profiles[i][x].append(v)
    return [dict(zip(p,labels(tuple(v) for v in p.values()))) for p in profiles]


def project(factors,maps,m):
    """Reject the first merged cell with different outputs, including forbidden rows."""
    out = []
    for j,(axes,table) in enumerate(factors):
        reduced,first = {},{}
        for inputs,v in table.items():
            m.pay('quotient_replay',1+len(axes))
            index = tuple(maps[i][x] for i,x in zip(axes,inputs))
            if index in reduced and reduced[index]!=v:
                return None,(j,axes,first[index],inputs)
            first.setdefault(index,inputs)
            reduced[index] = v
        out.append((axes,reduced))
    return out,None


def evaluate(p,domains,m):
    cache = {}
    for d in domains:
        if d not in cache:
            outputs = [VM(m,512).run(p,{'$n':x}) for x in d]
            require(all(type(y) is int for y in outputs),'integer class required')
            cache[d] = dict(zip(d,labels(outputs)))
    return [cache[d] for d in domains]


@dataclass
class LabelWorld:
    """OpenLab can probe only the observed class labels of one argument."""
    m: Meter
    values: dict
    tree: tuple = ()
    constants: tuple = ()

    @property
    def n(self):
        return len(self.values)

    def probe(self,x):
        self.m.pay('class_probe')
        return self.values[x]


def induce(domain,target,m,prior=None):
    """Ask the native OpenLab fitter for an executable coordinate labelling."""
    world = LabelWorld(m,dict(zip(domain,target)))
    data = lab.initial()
    engine = lab.Lab(world,data,data['agent'],{})
    for x in domain:
        engine.request(['probe',x])
    bank = [1,'$n']
    if prior is not None:
        bank.append(prior)
    for k in range(2,min(len(domain),9)):
        bank.extend([['%','$n',k],['//','$n',k]])
    # Give the reflective VM a typed subproblem. Its return is proposal code.
    p = VM(m,4096,engine.request).run(request('induce','$bank','$classes'),
                                       {'$bank':bank,'$classes':engine.ys})
    m.pay('label_code',size(p,128))
    return p


def layout(task,maps,reduced,m):
    domains = []
    for i,mapping in enumerate(maps):
        m.pay('class_weight',len(mapping))
        counts = Counter(mapping.values())
        domains.append(range(len(counts)))
        if not task.extreme and any(n>1 for n in counts.values()):
            reduced.append(((i,),{(v,):w for v,w in counts.items()}))
    # Choose the smallest immediate table in the compressed space.
    sizes = tuple(map(len,domains))
    w = World(sizes,task.scopes,frozenset(range(len(sizes))))
    order = []
    while w.active:
        m.pay('class_plan',len(w.scopes)+len(w.active))
        scopes = {i:{i} for i in w.active}
        for s in w.scopes:
            m.pay('class_join',len(s)**2)
            for i in s:
                scopes[i].update(s)
        i = min(w.active,key=lambda i:(prod(sizes[j] for j in scopes[i]),i))
        w,_ = w.intervene(i,m)
        order.append(i)
    value,trace = task._contract(order,m,domains,reduced)
    return value,dict(classes=list(sizes),order=order,peak=max(r[2] for r in trace))


def plan(task,tree,exchange,goal,factors,m):
    root,domain = task.op,tree.args[1].op
    channel = digest([CONTRACT,root,domain])
    original = exchange.state.get('quotients',{}).get(channel)
    row = dict(original) if original else dict(root=root,domain=domain,program=None,source=None,
                                                uses=0,window=[],skips=0)
    window = row['window']
    m.pay('label_govern',1+len(window))
    spent = sum(cost for cost,saved in window)
    saved = sum(saved for cost,saved in window)
    # Compare replay and fitting against the avoided full profile and its
    # mandatory replay. Include failed trials in the same rolling window.
    replay = sum((1+len(a))*len(t) for a,t in factors)
    baseline = sum(task.sizes)+replay
    probe = len(window)<3 or saved>spent or row['skips']>=3
    goal.record('govern',decision='try' if probe else 'defer',spent=spent,saved=saved,
                profile=baseline,samples=len(window))
    cost = credit = 0
    maps = reduced = None
    if row['program'] is not None and probe:
        # Every route needs a full factor replay. Price it separately from
        # optional label evaluation and the compressed minimality check.
        room = m.cap-m.paid
        require(room>=replay,'insufficient credit for factor replay')
        sub = Meter(replay+min(baseline,(room-replay)//4))
        goal.record('reserve',replay=replay,optional=sub.cap-replay)
        try:
            proposal = exchange.knowledge.find('quotient',digest([channel,row['program']]))
            p = exchange.knowledge.resolve(proposal)
            maps = evaluate(p,task.domains,sub)
            reduced,bad = project(factors,maps,sub)
            if bad is not None:
                exchange.job.witnesses.add(Witness('expressibility',CONTRACT,bad,'openlab',(goal.task,)))
                goal.record('counterexample',factor=bad[0],axes=list(bad[1]),a=list(bad[2]),b=list(bad[3]))
            else:
                # A valid but unnecessarily fine labelling can multiply
                # contraction work. Check minimality on the smaller tables.
                compact = profile([range(len(set(d.values()))) for d in maps],reduced,sub)
                require(all(len(set(d.values()))==len(d) for d in compact),'redundant labels')
                row['uses'] += 1
                credit = baseline + replay
                goal.record('verified_label',sub.paid,method=proposal.id,source=proposal.source)
        except (Fault,Exhausted,*UNSUPPORTED):
            reduced = None
            goal.record('label_failed',sub.paid)
        finally:
            cost += sub.paid
            m.pay('label_trial',sub.paid)
    if reduced is None:
        maps = profile(task.domains,factors,m)
        reduced,bad = project(factors,maps,m)
        require(bad is None,'invalid coordinate quotient')
    require(any(len(set(d.values()))<len(d) for d in maps),'no interchangeable values')
    value,ev = layout(task,maps,reduced,m)
    research = exchange.research
    # Fit only after a complete exact calculation. A failed fit cannot
    # turn that calculation into an abstention.
    if probe and not credit and research.cap>research.paid:
        training = next((i for i,d in enumerate(maps) if 1<len(set(d.values()))<len(d)),None)
        if training is not None:
            sub = Meter(min(research.cap-research.paid, max(1024,baseline*3)))
            try:
                p = induce(task.domains[training],list(maps[training].values()),sub,row['program'])
                predicted = evaluate(p,task.domains,sub)
                sub.pay('label_validate',sum(task.sizes))
                require(predicted==maps,'label does not reproduce every axis')
                row.update(program=p,source=goal.task,uses=0)
                goal.record('nominated',sub.paid,method=digest([channel,p]),program=p,
                            prior_proposed=bool(original and original['program'] is not None))
            except (Fault,Exhausted,*UNSUPPORTED):
                goal.record('unfitted',sub.paid)
            finally:
                cost += sub.paid
                for name,amount in sub.count.items():
                    research.pay(name,amount)
    if probe and (cost or credit):
        row.update(window=(window+[[cost,credit]])[-8:],skips=0)
    elif not probe:
        row['skips'] += 1
    if original or cost:
        exchange.quotient = channel,row
    goal.record('contract',m.paid,**ev)
    return value,dict(ev,reused=bool(credit),method=digest([channel,row['program']]) if row['program'] is not None else None)


def attempt(ctx,exchange,cap):
    tree,m = ctx['task'],Meter(cap)
    goal = exchange.goal(ctx['task_digest'],CONTRACT,'represent','finite alphabet','quotient.project')
    ev = dict(contract=CONTRACT)
    try:
        task = Task(tree,m)
        factors = []
        for f in task.factors:
            axes,t,guard = f
            require(prod(task.sizes[i] for i in axes)<=4096,'wide alphabet factor')
            factors.append(task.table(axes,t,guard,m))
        value,details = plan(task,tree,exchange,goal,factors,m)
        ev.update(details)
        result = dict(status='candidate',kind='computed',answer=value)
    except (Exhausted,*UNSUPPORTED) as exc:
        reason = 'quotient budget' if isinstance(exc,Exhausted) else str(exc)[:120]
        goal.record('fallback',reason=reason)
        result = dict(status='no_candidate',reason=reason)
    return dict(result,paid=m.paid,ledger=dict(m.count),evidence=ev)
