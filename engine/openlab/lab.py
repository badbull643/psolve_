"""Each researcher is a program. It can test any program, inspect failures,
invoke a supplied linear instrument, and emit its own replacements.
"""
import invention
from psolve.universal_discovery import Meter, Exhausted
from inquiry.spaces import UNSUPPORTED
from .machine import VM, Fault, size, need
from .world import World
from .fit import fit
from .seed import seed, plain

CHALLENGE = [17,19,24,27,31,36,41,47]
DECLINE = (Fault,*UNSUPPORTED,TypeError,KeyError)


def initial():
    return dict(version=1,agent=seed(),book=[],memory=[],history=[],pending=[],lineage=[],turn=0)


def check(d):
    try:
        need(d.keys()==initial().keys() and d['version']==1)
        size(d['agent'])
        for key in ('book','memory','pending'):
            for program in d[key]:
                size(program)
        need(len(d['history'])<=4 and len(d['pending'])<=12)
    except (Fault,KeyError,AttributeError,TypeError):
        raise ValueError('invalid open lab') from None


class Lab:
    def __init__(self, world, data, agent, log):
        self.world, self.log = world, log
        self.m = world.m
        self.xs, self.ys, self.columns = [],[],{}
        self.hit = None
        self.env = {'$self':agent,'$task':world.tree,'$limit':world.n,
                    '$memory':data['memory'],'$book':data['book'],
                    '$constants':world.constants,'$past':data['history'][-1:] and
                    data['history'][-1]['witnesses']}
        self.children = []
        self.log.update(agent=invention.digest(agent),probes=[],tests=0,
                        witnesses=[],spawns=[],questions=0)

    def value(self, p, i):
        v = VM(self.m,3000).run(p,{'$n':i,'$task':self.world.tree})
        need(type(v) is int and v.bit_length()<=256)
        return v

    def test(self, p, features, z):
        self.log['tests'] += 1
        need(len(self.xs)>=5)
        for x,y in zip(self.xs,self.ys):
            if self.value(p,x)!=y:
                return 0
        # Require unseen checks even when the scientist chose some of the
        # challenge sites itself. A scientist cannot nominate its own grade.
        extra = [x for x in CHALLENGE+list(range(48,64)) if x not in self.xs]
        need(len(extra)>=len(CHALLENGE))
        checks = extra[:len(CHALLENGE)]
        if self.world.stress>max(CHALLENGE) and self.world.stress not in self.xs+checks:
            checks.append(self.world.stress)
        for i in checks:
            y = self.world.probe(i)
            v = self.value(p,i)
            if v!=y:
                if len(self.log['witnesses'])<8:
                    self.log['witnesses'].append([i,v,y])
                return 0
        answer = self.value(p,self.world.n)
        self.hit = dict(program=p,features=features,coordinate=z,answer=answer,
                        checked=checks,recall=p in self.env['$book'])
        return features or [1]

    def signals(self, bank):
        seen = set()
        for p in bank:
            self.m.pay('open_index',size(p))
            key = invention.digest(p)
            if key not in self.columns:
                self.columns[key] = tuple(self.value(p,i) for i in self.xs)
            ys = self.columns[key]
            if ys not in seen:
                seen.add(ys)
                yield p,ys

    def request(self, msg):
        op,*args = msg
        self.m.pay('open_request',size(msg))
        if op == 'spawn':
            p, = args
            need(len(self.children)<6)
            if p!=self.env['$self'] and p not in self.children:
                self.children.append(p)
                self.log['spawns'].append(invention.digest(p))
            return 1
        if op == 'witnesses':
            return self.log['witnesses']
        if self.hit is not None:
            return 1
        if op == 'world':
            edits, = args
            return self.world.experiment(edits)
        if op == 'induce':
            # Invent a subproblem by giving the fitter a new target vector.
            bank, target = args
            need(type(target) is list and len(target)==len(self.xs)
                 and all(type(y) is int for y in target))
            return fit(list(self.signals(bank)),target,self.m)[0]
        if op == 'probe':
            i, = args
            y = self.world.probe(i)
            if i not in self.xs:
                need(len(self.xs)<64)
                self.xs.append(i)
                self.ys.append(y)
                self.log['probes'].append([i,y])
                self.columns.clear()
            return y
        self.log['questions'] += 1
        try:
            if op=='test':
                p, = args
                return int(bool(self.test(p,[],0)))
            if op=='fit':
                bank = args[0]
                need(type(bank) is list and len(bank)<=96)
                p,used = fit(list(self.signals(bank)),self.ys,self.m)
                return self.test(p,used,args[1] if len(args)>1 else 0)
        except Fault:
            return 0
        raise Fault()

    def run(self):
        vm = VM(self.m,160000,self.request)
        try:
            vm.run(self.env['$self'],self.env)
        except Fault:
            self.log['fault'] = True
        return self.hit


def attempt(mission,data,cap,mode='frozen',agent=None):
    m = Meter(cap)
    ev = {}
    children = []
    out = dict(name='open',status='no_candidate',evidence=ev)
    try:
        world = World(mission,m)
        ev['task'] = world.key
        if agent is None:
            agent = {'fixed':seed, 'plain':plain}.get(mode,lambda:data['agent'])()
        lab = Lab(world,data,agent,ev)
        children = lab.children
        hit = lab.run()
        if hit:
            ev.update(hit)
            out.update(status='candidate',answer=hit['answer'],kind='conjecture')
        else:
            out['reason'] = 'no survivor'
    except (Exhausted,*DECLINE) as exc:
        out['reason'] = 'open budget' if isinstance(exc,Exhausted) else str(exc)[:140] or 'declined'
    return dict(out,paid=m.paid,ledger=dict(m.count)),children


def compete(mission,data,cap,mode):
    """An acquired investigator can no longer monopolise the work queue.
    Reserve at least two thirds of this route for the founding researcher
    if its challenger fails. Keep both trials and their charges.
    """
    if mode not in ('full','frozen','memory') or data['agent']==seed():
        return attempt(mission,data,cap,mode)
    first,kids = attempt(mission,data,cap//3,mode)
    if first['status']=='candidate':
        return first,kids
    other,more = attempt(mission,data,cap-first['paid'],'fixed')
    other['evidence']['earlier'] = first
    other['paid'] += first['paid']
    for k,v in first['ledger'].items():
        other['ledger'][k] = other['ledger'].get(k,0)+v
    return other,kids+more
