"""V105b · verbs on terms (sets, conditions, whole problems), and compare-as-anti-unification.

Each verb takes terms and returns a term together with its return obligation (how the result relates back).
These are the operations naming is built from, and level-2 abstraction uses `compare` on named objects.

  restrict(t, x, value)        fix a variable:           t[x := value]                  obligation: holds for this x only
  transform(t, S, image)       replace a variable by an image (e.g. S by {e})            obligation: the map S -> image
  collect(e, D, cond)          the set {e in D | cond}                                   obligation: membership
  lift(t, S, D)                a quantifier over S re-ranged over D                      obligation: S is a subset of D
  combine(op, a, b)            pair, sum, product, conjunction ...                       obligation: projections
  compare(a, b)                anti-unification: the shared template and the places where a and b differ
  name(t, label, evidence)     a defined symbol                                          obligation: the definition
"""
from . import terms as TM

class Result:
    def __init__(self, term, verb, obligation):
        self.term, self.verb, self.obligation = term, verb, obligation
    def __repr__(self): return f'{self.verb}: {TM.show(self.term)}  [{self.obligation}]'

def restrict(t, x, value):
    return Result(TM.substitute(t, x, TM.wrap(value)), 'restrict', f'holds for {x} = {TM.show(TM.wrap(value))} only')

def transform(t, S, image):
    return Result(TM.substitute(t, S, image), 'transform', f'{S} replaced by {TM.show(image)}')

def collect(e, D, cond):
    return Result(TM.setof(e, D, cond), 'collect', f'membership: an element is in the set exactly when the condition holds')

def lift(t, S, D):
    """Re-range every quantifier over the variable S so that it ranges over D (S a subset of D)."""
    def go(u):
        if u.op in TM.BINDERS and u.args[1].op == 'var' and u.args[1].args[0] == S:
            return TM.Node(u.op, u.args[0], D, *[go(x) if isinstance(x, TM.Node) else x for x in u.args[2:]])
        if u.op in ('const',): return u
        return TM.Node(u.op, *[go(x) if isinstance(x, TM.Node) else x for x in u.args])
    return Result(go(t), 'lift', f'quantifiers over {S} now range over the whole ground set')

def combine(op, a, b):
    return Result(TM.Node(op, TM.wrap(a), TM.wrap(b)), 'combine', f'{op} of the two parts')

def name(t, label, evidence):
    return Result(t, 'name', f'{label} := {TM.show(t)} ({evidence})')

# ---------------------------------------------------------------- compare: anti-unification
class Hole:
    def __init__(self, k, a, b): self.k, self.a, self.b = k, a, b
    def __repr__(self): return f'?{self.k}'

def _rename_bound(t, mapping, counter=None):
    """Bound-variable names are irrelevant to structure: rename them canonically (in order of appearance)."""
    counter = counter if counter is not None else [0]
    if t.op == 'var': return TM.Node('var', mapping.get(t.args[0], t.args[0]))
    if t.op in TM.BINDERS:
        v = t.args[0].args[0]; nv = f'_b{counter[0]}'; counter[0] += 1; m = dict(mapping); m[v] = nv
        return TM.Node(t.op, TM.Node('var', nv), _rename_bound(t.args[1], mapping, counter),
                       *[_rename_bound(x, m, counter) if isinstance(x, TM.Node) else x for x in t.args[2:]])
    if t.op == 'const': return t
    return TM.Node(t.op, *[_rename_bound(x, mapping, counter) if isinstance(x, TM.Node) else x for x in t.args])

# ---------------------------------------------------------------- V110: comparison up to equivalence (normal forms)
COMMUTATIVE = ('add', 'mul', 'and', 'or', 'eq', 'ne')
FLIP = {'gt': 'lt', 'ge': 'le'}

def normalize(t):
    """A normal form, so that terms that differ only in notation compare as equal: arguments of commutative operations
    sorted, > and >= turned round into < and <=, double negation removed, constant arithmetic folded, and the
    one-point simplifications applied."""
    if not isinstance(t, TM.Node) or t.op in ('const', 'var', 'param'): return t
    t = simplify(t)
    if not isinstance(t, TM.Node) or t.op in ('const', 'var', 'param'): return t
    args = [normalize(x) if isinstance(x, TM.Node) else x for x in t.args]
    op = t.op
    if op in FLIP: op = FLIP[op]; args = [args[1], args[0]]
    if op == 'not' and isinstance(args[0], TM.Node) and args[0].op == 'not': return args[0].args[0]
    if op in ('add', 'mul', 'sub') and all(isinstance(x, TM.Node) and x.op == 'const' and isinstance(x.args[0], int) for x in args):
        a, b = args[0].args[0], args[1].args[0]
        return TM.Node('const', a + b if op == 'add' else a * b if op == 'mul' else a - b)
    if op in COMMUTATIVE: args = sorted(args, key=lambda x: TM.show(x) if isinstance(x, TM.Node) else repr(x))
    return TM.Node(op, *args)

def compare(a, b, free_a=(), free_b=(), normal=True, merge=True):
    """compare up to equivalence: both terms are put in normal form first; holes that carry the same pair of parts
    are merged (V27's rule: what is forced to be equal is one thing, not two)."""
    if normal: a, b = normalize(a), normalize(b)
    T, holes, frac = _compare(a, b, free_a, free_b)
    if merge and holes:
        key = {}; keep = []
        def sub(t):
            if not isinstance(t, TM.Node): return t
            if t.op == 'hole':
                h = t.args[0]; k = (TM.show(h.a) if isinstance(h.a, TM.Node) else repr(h.a), TM.show(h.b) if isinstance(h.b, TM.Node) else repr(h.b))
                if k not in key:
                    nh = Hole(len(keep), h.a, h.b); key[k] = nh; keep.append(nh)
                return TM.Node('hole', key[k])
            return TM.Node(t.op, *[sub(x) for x in t.args])
        T = sub(T); holes = keep
    return T, holes, frac

def _compare(a, b, free_a=(), free_b=()):
    """Anti-unify two terms: the most specific template T with holes such that T[holes := parts of a] = a and
    T[holes := parts of b] = b. Free variables listed in free_a / free_b (e.g. each problem's index variable) are
    treated as the same position. Returns (template, holes, shared_fraction)."""
    ra = _rename_bound(a, {v: f'_f{i}' for i, v in enumerate(free_a)})
    rb = _rename_bound(b, {v: f'_f{i}' for i, v in enumerate(free_b)})
    holes = []; same = [0, 0]
    def go(x, y):
        same[1] += 1
        if isinstance(x, TM.Node) and isinstance(y, TM.Node) and x.op == y.op and len(x.args) == len(y.args):
            if x.op == 'const':
                if _eqc(x.args[0], y.args[0]): same[0] += 1; return x
            elif x.op in ('var', 'param'):
                if x.args[0] == y.args[0]: same[0] += 1; return x
            else:
                same[0] += 1
                return TM.Node(x.op, *[go(p, q) if isinstance(p, TM.Node) else p for p, q in zip(x.args, y.args)])
        h = Hole(len(holes), x, y); holes.append(h)
        return TM.Node('hole', h)
    T = go(ra, rb)
    return T, holes, same[0] / max(1, same[1])

def _eqc(x, y):
    try: return x == y and type(x) == type(y)
    except Exception: return False

def show_template(T):
    def s(t):
        if t.op == 'hole': return repr(t.args[0])
        if t.op in ('var', 'param', 'const'): return TM.show(t)
        return TM.show(TM.Node(t.op, *[TM.Node('var', repr(x.args[0])) if isinstance(x, TM.Node) and x.op == 'hole' else x for x in t.args])) \
            if not any(isinstance(x, TM.Node) and x.op != 'hole' and _has_hole(x) for x in t.args) else \
            TM.show(TM.Node(t.op, *[TM.Node('var', s(x)) if isinstance(x, TM.Node) else x for x in t.args]))
    return s(T)

def _has_hole(t):
    return any(x.op == 'hole' for x in TM.walk(t)) if isinstance(t, TM.Node) else False

# ---------------------------------------------------------------- simplify (one-point rules): a verb that rewrites terms
def simplify(t):
    """member(x, {e}) -> x = e;   exists(q in {e}: P(q)) -> P(e);   forall(q in {e}: P(q)) -> P(e)."""
    if not isinstance(t, TM.Node) or t.op in ('const', 'var', 'param'): return t
    args = [simplify(x) if isinstance(x, TM.Node) else x for x in t.args]
    if t.op == 'member' and args[1].op == 'singleton':
        return TM.Node('eq', args[0], args[1].args[0])
    if t.op in ('exists', 'forall') and args[1].op == 'singleton':
        return simplify(TM.substitute(args[2], args[0].args[0], args[1].args[0]))
    return TM.Node(t.op, *args)

def family_term(index_var, ground_name, clause_data):
    """The family {e in ground : clause} as a term, with the ground set as a named variable."""
    clause = simplify(TM.from_data(clause_data))
    return TM.setof(TM.var('__e'), TM.var(ground_name), clause)

# ---------------------------------------------------------------- V107: the three remaining core verbs
def reverse(f, domain):
    """The inverse of an operation on a finite domain (a table). Legal when the operation is injective there."""
    table = {}
    for x in domain:
        y = f(x)
        if y in table: raise IllegalVerb(f'reverse: not injective ({x!r} and {table[y]!r} both give {y!r})')
        table[y] = x
    inv = lambda y: table[y]
    return Result(inv, 'reverse', f'valid on the image of {len(table)} points only')

def group(items, maps=None, key=None):
    """The quotient of a finite collection by an equivalence: given by maps (the orbit of x under the group they
    generate) or by a key function. Returns classes with a chosen representative each."""
    items = list(items); classes = {}
    if key is not None:
        for x in items: classes.setdefault(key(x), []).append(x)
        reps = {k: v[0] for k, v in classes.items()}
    else:
        seen = {}; reps = {}
        for x in items:
            if x in seen: continue
            orbit = repeat(lambda S: S | {m(y) for y in S for m in maps}, frozenset([x]), max_steps=64).term
            r = min(orbit, key=repr); reps[r] = r; classes[r] = sorted(orbit, key=repr)
            for y in orbit: seen[y] = r
    return Result(dict(classes=classes, reps=reps), 'group', f'{len(items)} items in {len(classes)} classes; '
                  'an answer about a class holds for every member (the condition must be invariant under the maps)')

def repeat(step, start, max_steps=1000, until=None):
    """Iterate step from start to a fixed point (closure), or until a test holds. The obligation is the termination
    certificate: the step count and the fixed point check."""
    x = start
    for i in range(max_steps):
        y = step(x)
        if y == x: return Result(x, 'repeat', f'fixed point after {i} steps (certificate: step(x) = x)')
        if until is not None and until(y): return Result(y, 'repeat', f'stopping test met after {i + 1} steps')
        x = y
    raise IllegalVerb(f'repeat: no fixed point within {max_steps} steps (no termination certificate)')

class IllegalVerb(Exception):
    pass

# ---------------------------------------------------------------- legality rules and return obligations, for every verb
def _is_term(x): return isinstance(x, TM.Node)
LEGAL = {
    'restrict':  lambda t, x, v: _is_term(t) and x in TM.free_vars(t),
    'transform': lambda t, S, img: _is_term(t) and S in TM.free_vars(t) and _is_term(img),
    'collect':   lambda e, D, cond: _is_term(cond) and _is_term(D),
    'lift':      lambda t, S, D: _is_term(t) and _is_term(D),
    'combine':   lambda op, a, b: isinstance(op, str),
    'compare':   lambda a, b, *r: _is_term(a) and _is_term(b),
    'name':      lambda t, label, ev: isinstance(label, str) and bool(ev),
    'reverse':   lambda f, D: callable(f),
    'group':     lambda items, maps=None, key=None: (maps is not None) != (key is not None),
    'repeat':    lambda step, start, *r, **k: callable(step),
}
VERBS = dict(restrict=restrict, transform=transform, collect=collect, lift=lift, combine=combine, compare=compare,
             name=name, reverse=reverse, group=group, repeat=repeat)

def apply(verb, *args, **kw):
    """Apply a verb after checking its legality rule. Returns the verb's result (with its return obligation)."""
    if not LEGAL[verb](*args, **kw): raise IllegalVerb(f'{verb}: not legal for these arguments')
    return VERBS[verb](*args, **kw)


def push_not(t, neg=False):
    """Move negation inward (De Morgan; not exists = forall not; not forall = exists not), so that more conditions
    take the quantifier shapes that naming anchors on: the anchors are found up to this equivalence."""
    if not isinstance(t, TM.Node): return t
    o = t.op
    if o == 'not': return push_not(t.args[0], not neg)
    if o in ('and', 'or'):
        oo = o if not neg else ('or' if o == 'and' else 'and')
        return TM.Node(oo, push_not(t.args[0], neg), push_not(t.args[1], neg))
    if o in ('forall', 'exists'):
        oo = o if not neg else ('exists' if o == 'forall' else 'forall')
        return TM.Node(oo, t.args[0], t.args[1], push_not(t.args[2], neg))
    return TM.Node('not', t) if neg else t


# ---------------------------------------------------------------- V113 H1: the V26 grammar's Separate and Abstract
def separate(items, interacts):
    """Separate: the finest partition of items such that no interaction crosses blocks (group by the relation,
    repeated to closure). Return obligation: an answer over the whole is a combination of the blocks' answers only if
    the problem factors across them, which must be checked (count: product; optimum of a sum: sum of optima)."""
    items = list(items); blocks = []; left = set(range(len(items)))
    while left:
        i = left.pop(); comp = {i}; frontier = [i]
        while frontier:
            u = frontier.pop()
            for v in list(left):
                if interacts(items[u], items[v]): left.discard(v); comp.add(v); frontier.append(v)
        blocks.append([items[k] for k in sorted(comp)])
    return Result(blocks, 'separate', f'{len(blocks)} blocks; combining block answers requires the factorisation check')

def abstract(items, key):
    """Abstract: replace items by their classes under an equivalence (a quotient), keeping one representative per
    class. Return obligation: what is concluded about a class must hold for every member (the equivalence has to
    preserve what the question depends on; for example a period of the condition, or a symmetry)."""
    r = group(items, key=key)
    return Result(r.term, 'abstract', 'conclusions about a class hold for its members only if the equivalence preserves the question')

LEGAL['separate'] = lambda items, interacts: callable(interacts)
LEGAL['abstract'] = lambda items, key: callable(key)
VERBS['separate'] = separate; VERBS['abstract'] = abstract
