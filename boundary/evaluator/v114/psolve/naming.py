"""Naming and reification of learned constraint families (V105 design §4 and §5).

The constraint-learning loop produces certified facts, one per failed candidate:
  up-closed conditions:   "every valid set uses an element of R"     (a requirement)
  down-closed conditions: "no valid set contains all of F"          (a forbidden set)
Naming asks whether these facts are instances of one family, indexed by something in the problem itself:

1  anchor    read the condition term; each quantified sub-condition gives a candidate index and a template
             - up-closed:   forall(v, D, clause(v, S)), D not depending on S:  T(v) = {e in ground : clause(v, {e})}
             - down-closed: quantifiers over S, forall(a, S, forall(b, S, ...body)):  lift them to the ground set;
               each assignment that violates the body gives the set of elements it uses
2  match     every learned fact must equal T(v) for some index v (anti-unification against the anchored template)
3  predict   generate T(v) for the indices not yet seen, and certify each instance against the encoding's own
             condition (a requirement: the whole ground set minus T(v) fails; a forbidden set: it fails)
4  define    the family becomes a named object: a term, its type, its evidence and its origin
5  reify     the named family generates every constraint at once (an operation), and the pattern
             "pick from each set of an indexed family" is stored as a procedure for later problems
Nothing here refers to a particular problem: the templates are read from the problem's own term.
"""
import itertools, time
from . import terms as TM
from . import termverbs as V

def _subterms_with_binder(t, op):
    for x in TM.walk(t):
        if x.op == op: yield x

def _mentions(t, name): return name in TM.free_vars(t)

def anchors_up(spec):
    """Quantified sub-conditions forall(v, D, clause) with D not depending on the decision variable."""
    S = spec.var_name; out = []
    for q in _subterms_with_binder(V.push_not(spec.cond_term), 'forall'):
        v = q.args[0].args[0]; D = q.args[1]; body = q.args[2]
        if not _mentions(D, S) and _mentions(body, S): out.append((v, D, body))
    return out

def anchors_down(spec):
    """Chains of quantifiers ranging over the decision variable: forall(a, S, forall(b, S, ... body))."""
    S = spec.var_name; out = []
    for q in _subterms_with_binder(V.push_not(spec.cond_term), 'forall'):
        vars_ = []; t = q
        while t.op == 'forall' and t.args[1].op == 'var' and t.args[1].args[0] == S:
            vars_.append(t.args[0].args[0]); t = t.args[2]
        if vars_: out.append((vars_, t))
    # keep only maximal chains
    out.sort(key=lambda a: -len(a[0]))
    keep = []
    for vs, body in out:
        if not any(set(vs) < set(k[0]) for k in keep): keep.append((vs, body))
    return keep

def template_up(spec, P, ground, v, D, body):
    """T(i) = {e in ground : clause(i, {e})}: the elements that alone satisfy the clause at index i."""
    S = spec.var_name; e = TM.var('__e')
    # composition of verbs: transform (S -> {e}), then collect (e over the ground set), indexed by restrict (v := i)
    clause = V.transform(body, S, TM.Node('singleton', e)).term
    family = V.collect(e, TM.Node('const', tuple(ground)), clause).term
    f = TM.compile_term(clause)
    Dval = TM.compile_term(D)(dict(P))
    idx = list(Dval)
    def T(i):
        env = dict(P); env[v] = i; out = []
        for g in ground:
            env['__e'] = g
            if f(env): out.append(g)
        return frozenset(out)
    defin = f'T({v}) = {{e in ground : {TM.show(clause).replace("__e", "e")}}}'
    T.template = TM.to_data(clause); T.composition = f'restrict({v} := i) . collect(e in ground) . transform({S} -> {{e}}) applied to the clause'
    return idx, T, defin

def family_down(spec, P, ground, vars_, body, deadline):
    """Lift quantifiers over S to the ground set; each violating assignment gives a candidate forbidden set:
    the values of the lifted variables plus the elements the body asks to be members of S."""
    S = spec.var_name
    members = [m.args[0] for m in TM.walk(body) if m.op == 'member' and m.args[1].op == 'var' and m.args[1].args[0] == S]
    mfs = [TM.compile_term(m) for m in members]
    # evaluate the body with S = whole ground set: violations at that point are exactly the configurations
    full = frozenset(ground)
    lifted = V.lift(body, S, TM.Node('const', tuple(ground))).term      # verb: lift quantifiers over S to the ground set
    bf = TM.compile_term(body)
    found = set()
    for combo in itertools.product(ground, repeat=len(vars_)):
        if time.time() > deadline: return None
        env = dict(P); env[S] = full; env.update(zip(vars_, combo))
        try:
            ok_here = bf(env)
        except Exception:
            continue
        if not ok_here:
            F = set(combo)
            for mf in mfs:
                try:
                    x = mf(env)
                    if x in full: F.add(x)
                except Exception: pass
            found.add(frozenset(F))
    defin = f'forbidden configurations: assignments of {", ".join(vars_)} in the ground set violating {TM.show(body)}'
    family_down.template = TM.to_data(TM.Not(body)); family_down.composition = f'lift({", ".join(vars_)} from {S} to the ground set) . collect(violating assignments) . restrict(to minimal sets)'
    return found, defin

def name_family(spec, P, S, cuts, ok, deadline, log):
    """Try to name the learned constraints. Returns dict(name, kind, definition, instances, evidence) or None.
    ok(x) is the encoding's own condition at the stated parameters (used to certify predictions)."""
    if getattr(spec, 'term', None) is None or not cuts: return None
    ground = list(S.ground); Gs = frozenset(ground)
    reqs = [c for k, c in cuts if k == 'at_least_one']; forb = [c for k, c in cuts if k == 'not_all']
    if reqs:
        for v, D, body in anchors_up(spec):
            if time.time() > deadline: return None
            try: idx, T, defin = template_up(spec, P, ground, v, D, body)
            except Exception as e: log.append(f'anchor {v}: cannot build template ({e!r})'); continue
            table = {}
            for i in idx:
                if time.time() > deadline: return None
                table[i] = T(i)
            inv = {}
            for i, R in table.items(): inv.setdefault(R, i)
            matched = [inv.get(R) for R in reqs]
            if any(m is None for m in matched):
                log.append(f'anchor {v}: {sum(m is not None for m in matched)} of {len(reqs)} learned requirements are instances; rejected')
                continue
            unseen = [i for i in idx if table[i] not in set(reqs)]
            bad = [i for i in unseen if ok(Gs - table[i])]           # a true requirement: removing it must fail
            if bad:
                log.append(f'anchor {v}: {len(bad)} predicted instances fail certification; rejected'); continue
            name = f'{spec.name}:requires[{v}]'
            log.append(f'named {name}: all {len(reqs)} learned requirements are instances; {len(unseen)} unseen instances predicted and certified')
            return dict(name=name, kind='requirement family', index=v, definition=defin,
                        template=T.template, composition=T.composition,
                        instances=[('at_least_one', table[i]) for i in idx if table[i]],
                        evidence=dict(learned=len(reqs), matched=len(reqs), predicted=len(unseen), certified=len(unseen)))
    if forb:
        for vars_, body in anchors_down(spec):
            if time.time() > deadline: return None
            res = family_down(spec, P, ground, vars_, body, deadline)
            if res is None: return None
            fam, defin = res
            minimal = {F for F in fam if not any(G < F for G in fam)}
            if not all(any(G <= F for G in minimal) for F in forb):
                log.append(f'anchor {vars_}: learned forbidden sets are not all covered by the lifted family; rejected'); continue
            unseen = [F for F in minimal if F not in set(forb)]
            bad = [F for F in unseen if ok(F)]
            if bad:
                log.append(f'anchor {vars_}: {len(bad)} predicted forbidden sets are actually valid; rejected'); continue
            name = f'{spec.name}:forbidden[{",".join(vars_)}]'
            log.append(f'named {name}: all {len(forb)} learned forbidden sets are covered; {len(unseen)} more predicted and certified')
            return dict(name=name, kind='forbidden family', index=vars_, definition=defin,
                        template=family_down.template, composition=family_down.composition,
                        instances=[('not_all', F) for F in minimal],
                        evidence=dict(learned=len(forb), predicted=len(unseen), certified=len(unseen)))
    return None

# ---------------------------------------------------------------- reuse: apply a stored procedure to a new problem
def apply_procedure(spec, P, S, proc, ok, deadline, log, sample=None):
    """Apply a procedure stored in the library (from an earlier problem) at the start, before any failure.
    proc['procedure'] is 'requirement family' or 'forbidden family'. Every generated instance is certified against
    THIS problem's condition, so reuse can never introduce a wrong constraint."""
    if getattr(spec, 'term', None) is None: return None
    ground = list(S.ground); Gs = frozenset(ground)
    if proc['procedure'] == 'requirement family':
        for v, D, body in anchors_up(spec):
            if time.time() > deadline: return None
            try: idx, T, defin = template_up(spec, P, ground, v, D, body)
            except Exception: continue
            inst = []
            for i in idx:
                if time.time() > deadline: return None
                R = T(i)
                if R: inst.append(R)
            checks = inst if sample is None else inst[:sample]
            if not inst or any(ok(Gs - R) for R in checks):
                log.append(f'reused procedure from {proc["origin"]} does not fit here (anchor {v})'); continue
            log.append(f'reused procedure "{proc["procedure"]}" from {proc["origin"]}: {len(inst)} requirements indexed by {v}, '
                       f'{len(checks)} certified against this problem')
            return dict(name=f'{spec.name}:requires[{v}]', kind='requirement family', index=v, definition=defin,
                        instances=[('at_least_one', R) for R in inst], reused_from=proc['origin'],
                        template=T.template, composition=T.composition,
                        evidence=dict(learned=0, predicted=len(inst), certified=len(checks)))
    if proc['procedure'] == 'forbidden family':
        for vars_, body in anchors_down(spec):
            res = family_down(spec, P, ground, vars_, body, deadline)
            if res is None: return None
            fam, defin = res
            minimal = [F for F in fam if not any(G < F for G in fam)]
            checks = minimal if sample is None else minimal[:sample]
            if not minimal or any(ok(F) for F in checks):
                log.append(f'reused procedure from {proc["origin"]} does not fit here'); continue
            log.append(f'reused procedure "{proc["procedure"]}" from {proc["origin"]}: {len(minimal)} forbidden sets, '
                       f'{len(checks)} certified against this problem')
            return dict(name=f'{spec.name}:forbidden[{",".join(vars_)}]', kind='forbidden family', index=vars_,
                        definition=defin, instances=[('not_all', F) for F in minimal], reused_from=proc['origin'],
                        evidence=dict(learned=0, predicted=len(minimal), certified=len(checks)))
    return None
