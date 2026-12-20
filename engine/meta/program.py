"""A typed B language for asking, intervening and constructing a new policy.

No interpreter here receives values, clauses, task names, solutions or keys.
A world exposes only incidence and domain cardinalities. The outputs of
research programs are themselves B programs, separate from the answers.
"""
from dataclasses import dataclass
from math import prod

from psolve import base_objects as B
from inquiry.spaces import require

# Sorts: sets of variables V, sets of occurrences R, scalar observations Q,
# experimental measurement E, policy generators G.
SIG = {
    'here': 'V', 'all': 'V', 'touch': 'VR', 'cover': 'RV',
    'omit': 'VVV', 'meet': 'VVV', 'size': 'VQ', 'volume': 'VQ',
    'occurrences': 'RQ', 'index': 'Q', 'plus': 'QQQ', 'minus': 'QQQ',
    'times': 'QQQ', 'then': 'QQQ', 'opposite': 'QQ',
    'cells': 'E', 'reads': 'E', 'front': 'E', 'peak': 'EE', 'gap': 'EEE',
    'hypothesis': 'QG', 'compare': 'GGEG', 'refine': 'GGEG',
    'vary': 'GVG', 'swap': 'GG',
}
MEASURES = ('cells','reads','front')
EXPAND = ('plus','minus','times','then')


def validate(p, wanted='G', depth=0):
    sig = SIG.get(p.op)
    require(depth <= 16 and sig and sig[-1] == wanted and len(p.args) == len(sig)-1,
            'invalid research expression')
    for t, sort in zip(p.args, sig[:-1]):
        validate(t, sort, depth+1)


@dataclass(frozen=True)
class World:
    sizes: tuple
    scopes: tuple
    active: frozenset

    @classmethod
    def create(cls, task):
        return cls(task.sizes, task.scopes, frozenset(range(len(task.sizes))))

    def intervene(self, axis, m):
        """Condition the structural model on choosing axis next."""
        m.pay('simulate', 2+len(self.scopes))
        used = [s for s in self.scopes if axis in s]
        kept = tuple(s for s in self.scopes if axis not in s)
        outside = frozenset().union(*used)-{axis}
        if outside:
            kept += (outside,)
        m.pay('model_ports', len(outside)+len(used))
        front = prod(self.sizes[i] for i in outside)
        cells = self.sizes[axis]*front
        reads = cells*(1+sum(len(s)+2 for s in used))
        return World(self.sizes, kept, self.active-{axis}), (cells, reads, front)


def ask(q, w, axis, m, cache):
    """Interpret a generated observation. Cache only within one decision."""
    k = (q, axis)
    m.pay('ask')
    if k in cache:
        return cache[k]
    op = q.op
    if op == 'blend':  # runtime-only instruction. Never loaded from storage.
        p,x,r,y = q.args
        v = p.atom*ask(x,w,axis,m,cache)+r.atom*ask(y,w,axis,m,cache)
        cache[k] = v
        return v
    args = [ask(c,w,axis,m,cache) for c in q.args]
    if op == 'here':
        v = frozenset((axis,))
    elif op == 'index':
        v = axis
    elif op == 'all':
        v = w.active
    elif op == 'touch':
        m.pay('incidence', len(w.scopes))
        v = tuple(s for s in w.scopes if not args[0].isdisjoint(s))
    elif op == 'cover':
        m.pay('projection', len(args[0]))
        v = frozenset().union(*args[0])
    elif op == 'omit':
        v = args[0]-args[1]
    elif op == 'meet':
        v = args[0]&args[1]
    elif op in ('size','occurrences'):
        v = len(args[0])
    elif op == 'volume':
        m.pay('volume',len(args[0]))
        v = prod(w.sizes[i] for i in args[0])
    elif op == 'then':
        v = tuple(x for arg in args for x in (arg if type(arg) is tuple else (arg,)))
    elif op == 'opposite':
        v = -args[0]
    else:
        x,y = args
        v = x+y if op == 'plus' else x-y if op == 'minus' else x*y
    cache[k] = v
    return v


def rollout(q, world, m):
    """Run a complete hypothetical intervention sequence on the current model."""
    w, order, trace = world, [], []
    while w.active:
        cache = {}
        i = min(w.active, key=lambda i: (ask(q,w,i,m,cache), i))
        order.append(i)
        w, measure = w.intervene(i,m)
        trace.append(measure)
    return order, trace


def objective(trace, m):
    m.pay('cost_model', len(trace))
    return sum(reads+front for _,reads,front in trace)


def observe(e, trace, m):
    m.pay('measure', len(trace))
    if e.op in MEASURES:
        i = MEASURES.index(e.op)
        return [r[i] for r in trace]
    values = observe(e.args[0],trace,m)
    if e.op == 'peak':
        return [max(values)]
    return [abs(x-y) for x,y in zip(values,observe(e.args[1],trace,m),strict=True)]


def scalar(q):
    return q.op != 'then'


def rewrite(a, q, rule):
    """A learned selector changes all occurrences of a measurement site,
    or changes the reduction used to observe it. A program edits a program.
    """
    a.m.pay('rewrite')
    if rule.op=='vary' and q.op=='here':
        return rule.args[1]
    op = q.op
    if rule.op=='swap':
        op = {'size':'volume','volume':'size'}.get(op,op)
    if q.kind!='apply':
        return q
    return a.call(op,*(rewrite(a,c,rule) for c in q.args))


def generate(a, program, world, log):
    """Run a higher-order program. A refine node manufactures hypotheses
    at use time from disagreements between the outputs of its child programs.
    """
    m = a.m
    traces = {}
    cache = {}

    def trial(q):
        if q not in traces:
            traces[q] = rollout(q,world,m)
        return traces[q]

    def execute(p):
        if p in cache:
            return cache[p]
        if p.op == 'hypothesis':
            return p.args[0]
        if p.op in ('vary','swap'):
            q = execute(p.args[0])
            result = rewrite(a,q,p)
            log.append(dict(rewrite=B.show(p),before=B.show(q),after=B.show(result)))
            cache[p] = result
            return result
        l,r,experiment = p.args
        left, right = execute(l), execute(r)
        candidates = [left,right]
        u,v = trial(left)[0],trial(right)[0]
        first = next((i for i,(x,y) in enumerate(zip(u,v)) if x!=y),None)
        if first is not None and p.op == 'refine':
            # Synthesize a new discriminant by fitting a linear combination
            # at the actual disagreement. Also admit non-numeric priorities.
            state = world
            for i in u[:first]:
                state = state.intervene(i,m)[0]
            if scalar(left) and scalar(right):
                env = {}
                dx,dy = (abs(ask(q,state,u[first],m,env)-ask(q,state,v[first],m,env))
                         for q in (left,right))
                # A tie may be resolved by the position itself.
                if dx and dy:
                    candidates.append(a.call('blend', a.atom(dy), left, a.atom(dx), right))
            candidates.extend(a.call('then',x,y) for x,y in ((left,right),(right,left)))
        values = [sum(observe(experiment,trial(q)[1],m)) for q in candidates]
        choice = candidates[min(range(len(values)),key=values.__getitem__)]
        log.append(dict(experiment=B.show(experiment), divergence=first,
                        interventions=len(candidates), scores=values, selected=B.show(choice),
                        invented=choice not in (left,right)))
        cache[p] = choice
        return choice

    q = execute(program)
    order, trace = trial(q)
    return q, order, trace
