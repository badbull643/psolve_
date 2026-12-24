"""Checks proofs by induction over definitions, independently of the engine that made them.

The engine (engine/genesis/induct.py) proves equations between terms over definitions by cases on Z and S. This
module shares no code with it. It accepts a proof only after replaying every move:

* Definitions must define total functions: well-kinded equations whose left sides are constructor patterns at most
  one level deep, covering every case exactly once, with recursion only on a strictly smaller argument at one fixed
  position, and calls only to earlier definitions. `eqn` must be the standard equality on naturals, since a case
  split on eqn(s, t) = true lets a proof use s = t.
* Lemmas are checked in order; each may use only lemmas before it.
* A rewrite step names an equation (a definition, an earlier lemma or a hypothesis), a direction and a position;
  the checker matches it there and replaces the subterm itself.
* A case split must be on a boolean term; induction must be on a variable no hypothesis mentions, with a fresh
  variable for the predecessor; cases on a natural (Z or S(m), m fresh) may be on any variable, and substitute into
  the hypotheses too; a hypothesis whose sides start with different constructors closes a branch; eqn(s, t) = true
  gives s = t; an instance of an earlier lemma may be added as a hypothesis; generalisation must use a fresh variable and replace the term everywhere; a
  substitution needs a hypothesis var = term with var not in term.

Terms are tuples (head, *args); ('v', name) is a variable; Z, S, true and false are the constructors. Every
variable of a statement is a natural.

    check(signature, definitions, lemmas, goal) -> (ok, reason)
    signature: {name: ((arg kinds...), result kind)}; definitions: [(name, [(lhs, rhs), ...])] in order;
    lemmas: [((lhs, rhs), certificate)]; goal: ((lhs, rhs), certificate).
"""
Z, T, F = ('Z',), ('true',), ('false',)
CONS = {'Z': ((), 'nat'), 'S': (('nat',), 'nat'), 'true': ((), 'bool'), 'false': ((), 'bool')}
EQN = [(('eqn', Z, Z), T), (('eqn', Z, ('S', ('v', 'y'))), F), (('eqn', ('S', ('v', 'x')), Z), F),
       (('eqn', ('S', ('v', 'x')), ('S', ('v', 'y'))), ('eqn', ('v', 'x'), ('v', 'y')))]


class Bad(Exception):
    pass


def need(cond, why):
    if not cond:
        raise Bad(why)


def is_var(t):
    return t[0] == 'v'


def vars_of(t, out=None):
    out = set() if out is None else out
    if is_var(t):
        out.add(t[1])
    else:
        for a in t[1:]:
            vars_of(a, out)
    return out


def subst(t, b):
    if is_var(t):
        return b.get(t[1], t)
    return (t[0],)+tuple(subst(a, b) for a in t[1:])


def replace_all(t, u, w):
    if t == u:
        return w
    if is_var(t):
        return t
    return (t[0],)+tuple(replace_all(a, u, w) for a in t[1:])


def at(t, path):
    for i in path:
        need(not is_var(t) and 1 <= i < len(t), 'bad position')
        t = t[i]
    return t


def put(t, path, w):
    if not path:
        return w
    i = path[0]
    need(not is_var(t) and 1 <= i < len(t), 'bad position')
    return t[:i]+(put(t[i], path[1:], w),)+t[i+1:]


def match(p, t, b):
    if is_var(p):
        if p[1] in b:
            return b[p[1]] == t
        b[p[1]] = t
        return True
    if is_var(t) or p[0] != t[0] or len(p) != len(t):
        return False
    return all(match(x, y, b) for x, y in zip(p[1:], t[1:]))


def ground_equal(p, t):
    return p == t


class Checker:
    def __init__(self, signature, definitions):
        self.sig = dict(signature)
        self.defs = {}
        self.order = []
        for name, eqs in definitions:
            self.define(name, eqs)

    # ------------------------------------------------------------ kinds
    def kind(self, t, env):
        if is_var(t):
            k = env.get(t[1], 'nat')
            env.setdefault(t[1], k)
            return k
        h = t[0]
        if h in CONS:
            aks, rk = CONS[h]
        else:
            need(h in self.sig, f'unknown function {h}')
            aks, rk = self.sig[h]
        need(len(aks) == len(t)-1, f'wrong number of arguments to {h}')
        for a, k in zip(t[1:], aks):
            if is_var(a) and a[1] not in env:
                env[a[1]] = k
            need(self.kind(a, env) == k, f'kind error in {h}')
        return rk

    def nat_term(self, t):
        env = {}
        k = self.kind(t, env)
        need(all(v == 'nat' for v in env.values()), 'a statement variable is not a natural')
        return k

    # ------------------------------------------------------------ definitions
    def define(self, name, eqs):
        need(name not in self.defs and name not in CONS, f'{name} defined twice')
        need(name in self.sig, f'{name} has no signature')
        aks, rk = self.sig[name]
        if name == 'eqn':
            need(sorted(map(repr, eqs)) == sorted(map(repr, EQN)), 'eqn is not the standard equality')
        rec_pos = None
        known = set(self.defs) | {name}
        for lhs, rhs in eqs:
            need(lhs[0] == name and len(lhs) == len(aks)+1, f'{name}: bad left side')
            seen = []
            for p, k in zip(lhs[1:], aks):
                need(depth_one(p), f'{name}: pattern deeper than one constructor')
                need(not (is_var(p) and False), '')
                if not is_var(p):
                    need(CONS[p[0]][1] == k, f'{name}: pattern of the wrong kind')
                seen += sorted(vars_of(p))
            need(len(seen) == len(set(seen)), f'{name}: a variable repeats in a pattern')
            env = {}
            self.kind(lhs, env)
            need(self.kind(rhs, env) == rk, f'{name}: right side of the wrong kind')
            need(vars_of(rhs) <= vars_of(lhs), f'{name}: right side has a new variable')
            for h in heads(rhs):
                need(h in CONS or h in known, f'{name} calls {h}, not defined before it')
            for call in calls(rhs, name):
                ok = []
                for i in range(1, len(lhs)):
                    p, a = lhs[i], call[i]
                    ok.append(i if (not is_var(p) and is_var(a) and a[1] in vars_of(p)) else None)
                choices = {i for i in ok if i is not None}
                rec_pos = choices if rec_pos is None else rec_pos & choices
                need(rec_pos, f'{name}: recursion not on a smaller argument at one position')
        # every case exactly once
        shapes = [(('Z', 'S') if k == 'nat' else ('true', 'false')) for k in aks]
        import itertools
        for combo in itertools.product(*shapes):
            hits = sum(all(is_var(p) or p[0] == c for p, c in zip(lhs[1:], combo)) for lhs, _ in eqs)
            need(hits == 1, f'{name}: case {combo} covered {hits} times')
        self.defs[name] = list(eqs)
        self.order.append(name)

    # ------------------------------------------------------------ steps
    def equation(self, label, lemmas, hyps):
        kind = label[0]
        if kind == 'def':
            need(label[1] in self.defs and 0 <= label[2] < len(self.defs[label[1]]), 'unknown definition')
            l, r = self.defs[label[1]][label[2]]
            return l, r, True
        if kind == 'lemma':
            need(0 <= label[1] < len(lemmas), 'lemma not available here')
            l, r = lemmas[label[1]]
            return l, r, True
        if kind == 'hyp':
            need(0 <= label[1] < len(hyps), 'no such hypothesis')
            s, t = hyps[label[1]]
            return s, t, False
        raise Bad('unknown label')

    def step(self, t, st, lemmas, hyps):
        label, d, path = st
        l, r, schematic = self.equation(label, lemmas, hyps)
        need(d in ('lr', 'rl'), 'bad direction')
        src, dst = (l, r) if d == 'lr' else (r, l)
        u = at(t, tuple(path))
        if schematic:
            b = {}
            need(match(src, u, b), f'step does not match: {label}')
            need(vars_of(dst) <= set(b), 'step leaves a variable unbound')
            w = subst(dst, b)
        else:
            need(ground_equal(src, u), f'hypothesis does not match: {label}')
            w = dst
        return put(t, tuple(path), w)

    def run(self, t, steps, lemmas, hyps):
        for st in steps:
            t = self.step(t, st, lemmas, hyps)
        return t

    # ------------------------------------------------------------ proofs
    def proof(self, goal, cert, lemmas, hyps, depth=0):
        need(depth < 400, 'proof too deep')
        l, r = goal
        tag = cert[0]
        if tag == 'join':
            need(self.run(l, cert[1], lemmas, hyps) == self.run(r, cert[2], lemmas, hyps), 'sides do not meet')
            return
        if tag == 'rw':
            self.proof((self.run(l, cert[1], lemmas, hyps), self.run(r, cert[2], lemmas, hyps)), cert[3], lemmas,
                       hyps, depth+1)
            return
        if tag == 'cases':
            c = cert[1]
            need(self.nat_term(c) == 'bool', 'case split on a term that is not boolean')
            ht = hyps+[(c, T)]
            if c[0] == 'eqn':
                ht = ht+[(c[1], c[2])]
            self.proof(goal, cert[2], lemmas, ht, depth+1)
            self.proof(goal, cert[3], lemmas, hyps+[(c, F)], depth+1)
            return
        if tag == 'induct':
            u, m = cert[1], cert[2]
            hv = set()
            for s, t in hyps:
                hv |= vars_of(s) | vars_of(t)
            need(u not in hv, 'induction on a variable a hypothesis mentions')
            need(m not in hv | vars_of(l) | vars_of(r) and m != u, 'predecessor variable not fresh')
            self.proof((subst(l, {u: Z}), subst(r, {u: Z})), cert[3], lemmas, hyps, depth+1)
            ih = (subst(l, {u: ('v', m)}), subst(r, {u: ('v', m)}))
            sm = ('S', ('v', m))
            self.proof((subst(l, {u: sm}), subst(r, {u: sm})), cert[4], lemmas, hyps+[ih], depth+1)
            return
        if tag == 'gen':
            term, g = cert[1], cert[2]
            hv = set()
            for s, t in hyps:
                hv |= vars_of(s) | vars_of(t)
            need(g not in hv | vars_of(l) | vars_of(r), 'generalised variable not fresh')
            need(self.nat_term(term) == 'nat', 'generalised term is not a natural')
            gv = ('v', g)
            self.proof((replace_all(l, term, gv), replace_all(r, term, gv)), cert[3], lemmas,
                       [(replace_all(s, term, gv), replace_all(t, term, gv)) for s, t in hyps], depth+1)
            return
        if tag == 'subst':
            k = cert[1]
            need(0 <= k < len(hyps), 'no such hypothesis')
            s, t = hyps[k]
            if is_var(s) and s[1] not in vars_of(t):
                a, b = s, t
            elif is_var(t) and t[1] not in vars_of(s):
                a, b = t, s
            else:
                raise Bad('substitution needs var = term')
            bb = {a[1]: b}
            self.proof((subst(l, bb), subst(r, bb)), cert[2], lemmas, [(subst(x, bb), subst(y, bb)) for x, y in hyps],
                       depth+1)
            return
        if tag == 'hypnorm':
            k = cert[1]
            need(0 <= k < len(hyps), 'no such hypothesis')
            s, t = hyps[k]
            nh = list(hyps)
            nh[k] = (self.run(s, cert[2], lemmas, hyps), self.run(t, cert[3], lemmas, hyps))
            self.proof(goal, cert[4], lemmas, nh, depth+1)
            return
        if tag == 'natcases':                     # a natural is Z or S(m); hypotheses may mention it
            u, m = cert[1], cert[2]
            hv = set()
            for s_, t_ in hyps:
                hv |= vars_of(s_) | vars_of(t_)
            need(m not in hv | vars_of(l) | vars_of(r) and m != u, 'predecessor variable not fresh')
            for val, c in ((Z, cert[3]), (('S', ('v', m)), cert[4])):
                bb = {u: val}
                self.proof((subst(l, bb), subst(r, bb)), c, lemmas, [(subst(x, bb), subst(y, bb)) for x, y in hyps],
                           depth+1)
            return
        if tag == 'absurd':                       # a hypothesis no values can satisfy
            k = cert[1]
            need(0 <= k < len(hyps) and clash(*hyps[k]), 'hypothesis is not contradictory')
            return
        if tag == 'eqhyp':                        # eqn(s, t) = true gives s = t
            k = cert[1]
            need(0 <= k < len(hyps), 'no such hypothesis')
            e, v = hyps[k]
            need(v == T and not is_var(e) and e[0] == 'eqn', 'not an eqn hypothesis')
            self.proof(goal, cert[2], lemmas, hyps+[(e[1], e[2])], depth+1)
            return
        if tag == 'inst':                         # an instance of an earlier lemma as a hypothesis
            i, b = cert[1], cert[2]
            need(0 <= i < len(lemmas), 'lemma not available here')
            for term in b.values():
                need(self.nat_term(term) == 'nat', 'instance term is not a natural')
            ll, lr = lemmas[i]
            self.proof(goal, cert[3], lemmas, hyps+[(subst(ll, b), subst(lr, b))], depth+1)
            return
        raise Bad(f'unknown move {tag}')

    def statement(self, l, r):
        kl, kr = self.nat_term(l), self.nat_term(r)
        need(kl == kr, 'sides of different kinds')
        env = {}
        self.kind(l, env)
        self.kind(r, env)


def clash(s, t):
    while s[0] == 'S' and t[0] == 'S':
        s, t = s[1], t[1]
    return s[0] in CONS and t[0] in CONS and s[0] != t[0]


def depth_one(p):
    if is_var(p):
        return True
    return all(is_var(a) for a in p[1:])


def heads(t, out=None):
    out = set() if out is None else out
    if not is_var(t):
        out.add(t[0])
        for a in t[1:]:
            heads(a, out)
    return out


def calls(t, name, out=None):
    out = [] if out is None else out
    if not is_var(t):
        if t[0] == name:
            out.append(t)
        for a in t[1:]:
            calls(a, name, out)
    return out


def check_lemmas(signature, definitions, lemmas):
    """Checks each lemma in order. Returns (number accepted before the first failure, reason or None)."""
    try:
        ck = Checker(signature, definitions)
    except Bad as e:
        return 0, f'definitions: {e}'
    done = []
    for i, ((l, r), cert) in enumerate(lemmas):
        try:
            ck.statement(l, r)
            ck.proof((l, r), cert, done, [])
        except (Bad, RecursionError) as e:
            return i, f'lemma {i}: {e}'
        done.append((l, r))
    return len(done), None


def check(signature, definitions, lemmas, goal):
    """(True, None) if every lemma and the goal's proof replay; else (False, reason)."""
    n, why = check_lemmas(signature, definitions, lemmas)
    if why:
        return False, why
    try:
        ck = Checker(signature, definitions)
        (l, r), cert = goal
        ck.statement(l, r)
        ck.proof((l, r), cert, [lm for lm, _ in lemmas], [])
    except (Bad, RecursionError) as e:
        return False, f'goal: {e}'
    return True, None
