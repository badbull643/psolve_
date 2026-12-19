import sys
"""Solve one encoded problem: python -m psolve.run ENCODING.py [--budget 600] [--library lib.json] [--out result.json]

Stages, each with a share of the time budget:
  1 direct      evaluate the answer at the stated size, if that finishes
  2 small cases vary each constant of the statement and evaluate the answer at small values
  3 describe    fit the small-case results with the description library; if nothing fits, certify why and build
  4 full size   for optimisation and counting: learn the condition's structure, then solve exactly, or search locally
  5 answer      choose by strength of evidence; write a plain-text evidence report and a JSON record
Nothing in this file refers to a particular problem.
"""
import argparse, json, os, random, sys, time
from fractions import Fraction as Fr
from .spec import Spec
from .evaluate import answer, shutdown
from .describe import describe_numeric, describe_bool, run_of
from .build import build_numeric, build_bool
from .structure import learn_forbidden, explain_check, cpsat, local_search, size_is_score, monotonicity, cegar
from .spaces import Subsets
from . import terms as TM
from . import spaces as SP

STRENGTH = {'exhaustive': 5, 'exact-structure': 4, 'pattern': 3, 'search': 2, 'partial': 1}

def norm(v):
    if isinstance(v, Fr): return int(v) if v.denominator == 1 else f'{v.numerator}/{v.denominator}'
    if isinstance(v, frozenset): return sorted(v)
    if isinstance(v, (list, tuple)): return [norm(x) for x in v]
    return v

def short(x, n=200):
    s = repr(norm(x)) if not isinstance(x, str) else x
    return s if len(s) <= n else s[:n] + ' ...'

def load_library(path):
    if path and os.path.exists(path): return json.load(open(path, encoding='utf-8'))
    return []

def sweep(spec, P, p, mode, deadline, per_eval=3.0, rng=None):
    """Evaluate the answer with constant p varied over small values. Invalid combinations are skipped."""
    seq = {}; skipped = []; timeouts = 0
    actual = P[p]; top = actual if isinstance(actual, int) else 30
    for v in range(0, max(top, 1) + 1):
        if time.time() > deadline: break
        if v == actual and mode == 'others_actual': break      # that is the direct evaluation
        Q = dict(P)
        if mode == 'others_small':
            for k in spec.numeric_params():
                if k != p: Q[k] = min(P[k], 3) if P[k] > 3 else P[k]
        Q[p] = v
        r = answer(spec, Q, min(per_eval, max(0.2, deadline - time.time())))
        if r['status'] == 'done': seq[v] = r['value']; timeouts = 0
        elif r['status'] == 'error': skipped.append(v)
        else:
            timeouts += 1
            if seq and timeouts >= 2: break
            if not seq and timeouts >= 3: break
    return seq, skipped

def solve(path, budget=600.0, library_path=None, seed=0):
    t0 = time.time(); rng = random.Random(seed)
    spec = Spec(path); rec = dict(problem=spec.name, kind=spec.kind, params=spec.params, budget=budget, stages={})
    lines = [f'EVIDENCE REPORT for {spec.name}', f'Question kind: {spec.kind}; constants: {spec.params}']
    try:
        if spec.kind != 'value': spec.space(spec.params)
    except Exception: pass
    for nt in getattr(spec, 'notes', []): lines.append('Reading the term: ' + nt)
    if spec.outside:
        rec.update(answer=None, strength=None, outside=spec.outside)
        lines.append(f'The problem is outside the solver format: {spec.outside}')
        return rec, '\n'.join(lines)
    errs = spec.problems()
    if errs:
        rec.update(answer=None, strength=None, format_errors=errs)
        lines.append('The encoding does not fit the format: ' + '; '.join(errs)); return rec, '\n'.join(lines)
    P = spec.params; library = load_library(library_path)
    from .witnesses import Registry
    reg = Registry(library, spec.name)                    # V114: witnesses as objects the engine reasons over
    def op_rec(op):
        # self-application: every operation keeps its own record (attempts, payoffs); one that never pays is demoted
        ops = next((e for e in library if e.get('level') == 'ops'), None)
        if ops is None: ops = dict(level='ops', origin='ops', record={}); library.append(ops)
        r = ops['record'].setdefault(op, dict(attempts=0, payoffs=0))
        r['demoted'] = r['attempts'] >= 6 and r['payoffs'] == 0
        return r
    def grow_language(verb_name, origin, composition):
        # the V76 open problem: a construction that worked becomes a named verb of the engine's own language
        e = next((x for x in library if x.get('level') == 'verb' and x.get('name') == verb_name), None)
        if e is None:
            library.append(dict(level='verb', name=verb_name, origin=origin, composition=composition, uses=1))
            lines.append(f'Language: new verb "{verb_name}" added, from {origin} ({composition})')
        else: e['uses'] = e.get('uses', 0) + 1
    def certificate(where, why):
        # failed naming is recorded as a certificate, so that later runs know what did not fit and why
        library.append(dict(level='certificate', origin=where, why=str(why)[:300]))
    cands = []    # (strength, value, how)
    end = lambda share: t0 + budget * share

    # 0 · unbounded or real objects (V106): symmetry, ordering by score, pruning, grids and polynomial certificates
    from .unbounded import stage as unbounded_stage
    ulog = []
    u = unbounded_stage(spec, P, end(0.9), ulog)
    lines.extend(ulog)
    if u is not None:
        cands.append(u); lines.append(f'ANSWER: {short(u[1])}   [evidence: {u[0]}; {u[2]}]')
        rec.update(answer=norm(u[1]), strength=u[0], how=u[2], seconds=round(time.time() - t0, 1))
        if library_path: json.dump(library, open(library_path, 'w', encoding='utf-8'), indent=0)
        return rec, '\n'.join(lines)
    if ulog:
        rec.update(answer=None, strength=None); lines.append('ANSWER: none found'); return rec, '\n'.join(lines)

    try:
        from .unbsearch import has_unbounded_inner
        unb = getattr(spec, 'cond_term', None) is not None and has_unbounded_inner(spec.cond_term)
    except Exception: unb = False

    def handle_direct(r):
        # remove the direct route's earlier partial answers: the latest run supersedes them
        cands[:] = [c for c in cands if not (c[0] == 'partial' and ('direct search' in c[2] or 'as far as the search got' in c[2] or 'the search did not finish' in c[2]))]
        rec['stages']['direct'] = {k: short(v) for k, v in r.items() if k not in ('trace',)}
        if r['status'] == 'done':
            if r.get('assumptions'):
                cands.append(('exact-structure', r['value'], 'evaluated at the stated size, with a stop rule checked on samples: ' + '; '.join(r['assumptions'])))
            else:
                cands.append(('exhaustive', r['value'], 'evaluated exhaustively at the stated size'))
            lines.append(f'Direct evaluation at the stated size finished in {r["seconds"]} s: {short(r["value"])}' +
                         (f' (example: {short(r.get("witness"))})' if r.get('witness') is not None else ''))
        elif r['status'] == 'error':
            lines.append(f'Direct evaluation failed with an error: {r.get("error")}')
        else:
            msg = f'Direct evaluation did not finish in {r["seconds"]} s'
            if spec.kind in ('all', 'sum') and r.get('found') is not None:
                msg += f'; searched up to {short(r.get("last"))}, found {short(r.get("found"))}'
                cands.append(('partial', r['value'], f'all solutions up to {short(r.get("last"))} (the search did not finish)'))
            if spec.kind == 'count' and r.get('partial_count') is not None:
                cands.append(('partial', r['partial_count'], f'count over an infinite space, as far as the search got ({short(r.get("last"), 60)}); last solution at {short(r.get("last_hit"), 60)}'))
                msg += f'; counted {r["partial_count"]} so far, searched to {short(r.get("last"), 60)}, last solution at {short(r.get("last_hit"), 60)}'
                msg += ' (a partial count: it is the answer only if no solutions lie beyond the searched range, which the solver has not proved)'
            if spec.kind in ('max', 'min') and r.get('value') is not None:
                cands.append(('partial', r['value'], 'best found before the direct search was stopped' +
                              (f' ({r["open"]} smaller cases still open: not ruled out)' if r.get('open') else '')))
                msg += f'; best so far {short(r["value"])}'
            lines.append(msg)


    bounds = []
    def describe_seq(p, mode, seq, skipped, win_end):
    # 2 + 3 · describe the small cases of one constant, build when nothing fits (V111: called by the small-case task
    # whenever its sequence has grown, instead of once after a fixed sweep)
        nps = spec.numeric_params()
        rec['stages'].setdefault('small_cases', {})
        import psolve.build as _B0; _B0.PRUNED = set()      # pruning by certificate is per sequence
        if True:
            if True:
                if True:
                    if len(seq) < 4: return
                    key = f'{p} | {mode}'
                    entry = dict(values={k: short(v, 60) for k, v in seq.items()}, skipped=skipped)
                    lines.append(f'Small cases, varying {p} ({mode.replace("_", " ")}): ' +
                                 ', '.join(f'{k}: {short(v, 30)}' for k, v in sorted(seq.items())))
                    isbool = all(isinstance(v, bool) for v in seq.values())
                    ds, certs = [], []
                    if not isbool:          # first: a defining relation built from verbs (no hand-written families)
                        from .verbs import describe_by_linear_relation
                        from .describe import Desc
                        lr = describe_by_linear_relation(seq, min(win_end, time.time() + 10))
                        if lr:
                            text, pred, npieces, checks = lr
                            # A4 (V97): push to the boundary: check the description on every computed term, including the
                            # smallest sizes it was not fitted on; it may hold only from some size on
                            try: bad = [k for k in sorted(seq) if seq[k] is not None and pred(k) != seq[k]]
                            except Exception: bad = []
                            if bad:
                                lines.append(f'  Boundary check: the relation misses the computed terms at {bad}; it holds from {p} = {max(bad) + 1} on')
                            # A5 / D4 / F2: rival relations; if they disagree at the stated size, compute the small case
                            # that splits them most evenly; abstain if they still disagree
                            from .general import all_relations, resolve_rivals
                            rivals = [(r_[0], r_[1]) for r_ in all_relations(seq, min(win_end, time.time() + 6))]
                            if len(rivals) > 1 and isinstance(P.get(p), int):
                                def comp_(n, sec):
                                    Q_ = dict(P)
                                    if mode == 'others_small':
                                        for k_ in nps:
                                            if k_ != p: Q_[k_] = min(P[k_], 3) if P[k_] > 3 else P[k_]
                                    Q_[p] = n; r_ = answer(spec, Q_, max(0.5, sec))
                                    return r_['value'] if r_['status'] == 'done' else None
                                rl = []
                                agreed = resolve_rivals(rivals, P[p], comp_, sorted(seq), min(win_end, time.time() + 15), rl)
                                lines.extend(rl)
                                if agreed is None and any('abstaining' in l for l in rl):
                                    reg.emit('rival disagreement', dict(rivals=rivals, target=P[p], compute=comp_, sizes=sorted(seq), param=p),
                                             origin=f'description of {p}')
                                    lr = None; ds = []
                                    lines.append('  The rival explanations were not resolved: no pattern is offered (abstention)')
                        if lr:
                            ds = [Desc('relation from verbs', text, pred, npieces, npieces, checks)]
                            # naming a sequence: the relation is its definition; its terms become usable by later builds
                            nm = f'{spec.name}:{p}'
                            if not any(e.get('name') == nm for e in library):
                                ks0 = min(seq)
                                try:
                                    terms = {n: str(pred(n)) for n in range(ks0, ks0 + 40)}
                                    library.append(dict(name=nm, formula=text, terms=terms, kind='named sequence',
                                                        definition=f'the sequence fixed by {text} and its first terms'))
                                    lines.append(f'  Named sequence {nm}: defined by its relation; stored with 40 terms')
                                except Exception: pass
                    if not ds and not isbool and any(e.get('level') == 'verb' and e.get('plan') for e in library):
                        from .build import describe_with_learned
                        lw = describe_with_learned(seq, library, lambda q, dl: describe_by_linear_relation(q, dl), min(win_end, time.time() + 10))
                        if lw:
                            ds = [Desc('learned verb', f'{lw[0]}, then {lw[2]}', lw[1], 2, 2, 2)]
                            lines.append(f'  Described with a verb the engine learned earlier: {lw[0]}')
                    if not ds and not isbool and all(isinstance(v, int) and v > 0 for v in seq.values()):
                        from .partition import factor
                        fs = {k: factor(v) for k, v in seq.items()}
                        ps = sorted({q for f in fs.values() for q in f})
                        if ps and max(ps) < 1000 and len(ps) <= 6:
                            lines.append('  Factor: every value factors into the primes ' + ', '.join(map(str, ps)))
                            reg.emit('product structure', dict(counts=dict(seq), param=p), origin=f'small cases of {p}')
                            preds = {}
                            for q in ps:
                                ex = {k: f.get(q, 0) for k, f in fs.items()}
                                d_ = describe_by_linear_relation(ex, min(win_end, time.time() + 3))
                                if not d_: preds = None; break
                                preds[q] = d_[1]
                            if preds:
                                def fpred(k, preds=preds):
                                    v = 1
                                    for q, pf in preds.items():
                                        e = pf(k)
                                        if e.denominator != 1 or e < 0: raise ValueError('exponent not a whole number')
                                        v *= q ** int(e)
                                    return v
                                ds = [Desc('exponents of primes, each described by verbs', 'product of p^e(n), each exponent sequence described', fpred, 2, 2, 2)]
                    if not ds and not isbool:
                        # A3 (V99): the failure certificate generates operations and prunes others. No verb relation with
                        # up to the largest piece set fits: differences and partial sums change the order of a relation by
                        # one, inside the certified range, so they are pruned; the inverse description is generated.
                        import psolve.build as _B
                        _B.PRUNED = {'differences a(n) - a(n-1)', 'partial sums'}
                        lines.append('  Certificate: no verb relation fits; pruned: differences, partial sums; generated: the inverse description')
                        reg.emit('no description', dict(seq=dict(seq), param=p), origin=f'small cases of {p}')
                        from .general import describe_by_inverse
                        inv = describe_by_inverse(seq, min(win_end, time.time() + 4))
                        if inv: ds = [Desc('inverse (named by its counting function)', inv[0], inv[1], 2, 2, 2)]
                    if not ds and not isbool:
                        from .conjecture import conjecture
                        cj = conjecture(seq, library, min(win_end, time.time() + 5), lines)
                        if cj: ds = [Desc('conjecture from named sequences', cj[0], cj[1], 2, 2, 2)]
                    if not ds and os.environ.get('PSOLVE_FAMILIES', '0') == '1':
                        ds, certs = (describe_bool(seq) if isbool else describe_numeric(seq))
                    blog = None
                    if not ds:
                        lines.append(f'  No description in the library fits. Certificates: ' + '; '.join(certs[:4]))
                        bdl = win_end if not op_rec('build').get('demoted') else time.time() + (win_end - time.time()) * 0.5
                        d, blog = (build_bool(seq, certs, deadline=bdl) if isbool
                                   else build_numeric(seq, certs, library, deadline=bdl))
                        lines.append(f'  Witness: {short(blog.get("witness"), 160)}')
                        lines.append(f'  Obligation: {blog.get("obligation")}')
                        lines.append(f'  Build result: {blog.get("result")}' + (f' -> {d.formula}' if d else ''))
                        entry['build'] = dict(blog, attempts=blog['attempts'][-12:])
                        ds = [d] if d else []
                        if d and blog.get('plan'):
                            grow_language(' then '.join(blog['plan']), f'a failed description of {spec.name}:{p} (witness {short(blog.get("witness"), 80)})',
                                          'built from the grammar for the obligation, checked on held-out terms')
                            for e in library:
                                if e.get('level') == 'verb' and e.get('name') == ' then '.join(blog['plan']): e['plan'] = blog['plan']
                        if d and not isbool:
                            ks, _ = run_of(seq)
                            try:
                                terms = {n: str(d.predict(n)) for n in range(ks[0], ks[0] + 40)}
                                library.append(dict(name=f'{spec.name}:{p}', formula=d.formula, terms=terms))
                            except Exception: pass
                    if ds:
                        d = ds[0]; entry['description'] = dict(family=d.family, formula=d.formula, heldout=d.heldout)
                        lines.append(f'  Description: {d.family}: {d.formula} (checked on {d.heldout} terms it was not fitted to)')
                        if mode == 'others_actual' or all(P[k] <= 3 for k in nps if k != p):
                            try:
                                pv = d.predict(P[p]); entry['prediction'] = short(pv)
                                cands.append(('pattern', pv, f'{d.family} in {p}, {d.heldout} held-out checks: {d.formula}'))
                                lines.append(f'  Prediction at {p} = {P[p]}: {short(pv)}')
                            except Exception as e:
                                lines.append(f'  Prediction at {p} = {P[p]} failed: {e!r}')
                    rec['stages']['small_cases'][key] = entry


    def full_stage(win_end):
        if any(c[0] == 'exhaustive' for c in cands) or spec.kind not in ('max', 'min', 'count', 'exists'): return
        for tag, x in run_full_stage(spec.path, P, win_end, seed, library):
            if tag == 'cand': cands.append(x)
            elif tag == 'line': lines.append(x)
            elif tag == 'st': rec['stages']['full_size'] = x
            elif tag == 'certificate':
                library.append(dict(level='certificate', origin=x[0], why=str(x[1])[:300]))
            elif tag == 'bound':
                bounds.append(x)
            elif tag == 'misfit':
                for e in library:
                    if e.get('origin') == x: e['misfits'] = e.get('misfits', 0) + 1
            elif tag == 'named':
                rec.setdefault('named_objects', []).append(x)
                if x.get('procedure') and not x.get('reused_from'):     # store the procedure that paid, with its origin
                    pr_ = x.get('promotion') or {}
                    entry = dict(procedure=x['procedure'], origin=x['name'], definition=x['definition'],
                                 payoff=1 if x.get('status') == 'optimal' else 0, template=x.get('template'),
                                 index=x.get('index'), composition=x.get('composition'), level=1,
                                 promotion=x.get('promotion'), type=x.get('type'),
                                 # amortisation: what obtaining and checking it cost, and what each reuse saves
                                 cost_seconds=round(pr_.get('learn_seconds', 0) + pr_.get('generate_seconds', 0), 3), saved_seconds=0.0)
                    lines.extend(abstract_level2(entry, library))
                    library.append(entry)
                elif x.get('reused_from'):
                    for e in library:
                        if e.get('origin') == x['reused_from']:
                            e['uses'] = e.get('uses', 0) + 1
                            # a reuse saves the learning it replaces (estimated by what learning cost at the origin)
                            e['saved_seconds'] = round(e.get('saved_seconds', 0) + (e.get('promotion') or {}).get('learn_seconds', 0), 3)
                    # the reused procedure produced this problem's own named family: record it, and compare (level 2)
                    if not any(e.get('origin') == x['name'] for e in library):
                        entry = dict(procedure=x['procedure'], origin=x['name'], definition=x['definition'], payoff=0,
                                     template=x.get('template'), index=x.get('index'), composition=x.get('composition'),
                                     level=1, built_by=x['reused_from'])
                        lines.extend(abstract_level2(entry, library))
                        library.append(entry)
    try: space_kind = type(spec.space(P)).__name__
    except Exception: space_kind = '?'
    key = f'{spec.kind}/{space_kind}'
    def witness_stage(until):
        # V107: name the witnesses (optimal small objects), scale the named template, bound the answer with it
        if spec.kind not in ('min', 'max') or any(c[0] in ('exhaustive', 'exact-structure') for c in cands): return
        try: Sx = spec.space(P)
        except Exception: return
        if not isinstance(Sx, (Subsets, SP.Functions)): return
        if op_rec('witness naming').get('demoted'): until = time.time() + (until - time.time()) * 0.5
        from .witness import stage as wstage
        from .verbs import describe_by_linear_relation
        op_rec('witness naming')['attempts'] += 1
        for p in spec.numeric_params():
            wlog = []
            r = wstage(spec, P, p, until, wlog, lambda seq, dl: describe_by_linear_relation(seq, dl))
            lines.extend(wlog)
            if r:
                cand, obj = r; cands.append(cand)
                obj.update(origin=obj['name'], level=1, procedure='witness template')
                library.append(obj)
                grow_language('scale a named witness template', f'witness naming of {obj["name"]}',
                              'collect optimal small objects . compare (anti-unify, coordinates affine in the size) . name . restrict(size := N) . evaluate . describe the scores')
                break
            else:
                certificate(f'{spec.name}:witness[{p}]', wlog[-1] if wlog else 'no witnesses')

    # ------------------------------------------------------------------------------------------------------------
    # V111 · cost-aware allocation. The operations are resumable tasks; each slice goes to the operation the plan (or,
    # when the planner is late, the V94 rule) picks; unused time returns to the pool; discovery has its own column.
    from . import scheduler as SC
    srng = random.Random(seed + 17)
    def level_now():
        return max((SC.LEVEL.get(c[0], 0) for c in cands), default=0)
    def done_exact():
        return any(c[0] == 'exhaustive' for c in cands)
    class Task:
        def __init__(self, name, plain): self.name, self.plain, self.finished, self.used, self.runs, self.block = name, plain, False, 0.0, 0, False
    class DirectT(Task):
        def __init__(self): super().__init__('direct', True); self.cap = 2.0 if not unb else 8.0; self.last = None; self.block = True
        def step(self, until):
            # the first run measures the checking rate; later runs use the whole block the plan gave (the plan's step is
            # the predicted time to finish: objects left / measured rate)
            cap = max(0.5, (until - time.time()) if self.runs else min(self.cap, until - time.time()))
            r = answer(spec, P, cap); handle_direct(r); self.runs += 1
            prog = 0.0
            if r['status'] in ('done', 'error'): self.finished = True
            else:
                sig = (r.get('partial_count'), r.get('value'), r.get('checked'))
                if self.last is not None and sig[:2] != self.last[:2] and sig[:2] != (None, None): prog = 0.05   # a new partial answer
                self.last = sig; self.cap *= 2                     # iterative deepening: the restart cost is counted
            return prog
        def table(self, K, sl, cur):
            dr = op_rec('direct'); pp = (dr['payoffs'] + 1) / (dr['attempts'] + 2)
            t_pay = self.cap * 2
            try:
                if spec.space(P).size() > 10 ** 7 * max(1.0, answer_end - time.time()):   # more objects than any rate can list
                    self.finished = True; return [0.0] * (K + 1)
            except Exception: pass
            # cost model: objects left divided by the measured checking rate (when the space is finite and measured)
            try:
                size = spec.space(P).size()
                chk = float(self.last[2]) if self.last and self.last[2] else 0.0
                if size and chk > 0: t_pay = size / (chk / max(0.5, self.cap / 2))
            except Exception: pass
            pp *= 0.7 ** max(0, self.runs - 1)                 # each restart without finishing lowers the chance
            return SC.gain_table(K, sl, 5, cur, pp, t_pay, step=True)
    class SmallT(Task):
        def __init__(self, p, mode):
            super().__init__(f'small[{p}|{mode}]', True); self.p, self.mode = p, mode; self.block = True
            self.v = 0; self.seq = {}; self.times = []; self.skipped = []; self.timeouts = 0; self.cap = 3.0
            self.need = SC.terms_needed(None); self.described_at = 0
            actual = P[p]; self.top = actual if isinstance(actual, int) else 30
        def predictor(self): return SC.fit_growth(sorted(self.times))
        def step(self, until):
            prog = 0.0
            while time.time() < until and not self.finished:
                if self.v > max(self.top, 1) or (self.v == P[self.p] and self.mode == 'others_actual'):
                    self.finished = True; break
                Q = dict(P)
                if self.mode == 'others_small':
                    for k in spec.numeric_params():
                        if k != self.p: Q[k] = min(P[k], 3) if P[k] > 3 else P[k]
                Q[self.p] = self.v
                pr = self.predictor(); want = max(3.0, 2.5 * pr(self.v)) if pr else self.cap
                left = end(0.97) - time.time()
                if pr and pr(self.v) > left:                     # the next case costs more than the whole budget left
                    lines.append(f'  Small cases ({self.p}): the next size ({self.v}) is predicted to take {pr(self.v):.0f} s, '
                                 f'more than the {left:.0f} s left; stopped'); self.finished = True; break
                room = until - time.time()
                if room < 0.5 * want and self.seq:              # this slice is too short for the next case: ask for a block
                    self.short_slices = getattr(self, 'short_slices', 0) + 1
                    if self.short_slices >= 3: self.finished = True
                    break
                cap = max(0.5, min(max(want, self.cap), room))  # never past the slice it was given
                t1 = time.time(); r = answer(spec, Q, cap); dt = time.time() - t1
                if r['status'] == 'done':
                    self.seq[self.v] = r['value']; self.times.append((self.v, dt)); self.v += 1; self.timeouts = 0; prog += 0.1
                elif r['status'] == 'error': self.skipped.append(self.v); self.v += 1
                else:
                    self.timeouts += 1; self.cap = cap * 2            # a larger cap next time (the cap adapts to the cost)
                    self.times = [x for x in self.times if x[0] != self.v] + [(self.v, cap * 1.5)]   # a timeout is a lower bound
                    if self.timeouts >= 3: self.finished = True
                    break
            if len(self.seq) >= 4 and len(self.seq) > self.described_at:
                n0 = len(cands); describe_seq(self.p, self.mode, self.seq, self.skipped, until if until > time.time() + 2 else time.time() + 5)
                self.described_at = len(self.seq)
                if len(cands) == n0: self.need = max(self.need, SC.terms_needed(len(self.seq) - 6))   # cost theorem
            return prog
        def table(self, K, sl, cur):
            t = SC.time_to_terms(len(self.seq), self.need, self.v, self.predictor(), cap=1e7)
            if t is None: t = 3.0 * max(1, self.need - len(self.seq))
            vr = op_rec('verbs relation'); pp = (vr['payoffs'] + 1) / (vr['attempts'] + 2)
            return SC.gain_table(K, sl, 3, cur, pp, t, step=True)
    class CountT(Task):
        # V112: count by parts (partition by shared constraints, repeated to closure; the product rule is checked
        # against brute force on small sizes first), at growing sizes; then a multiplicative conjecture over local types
        def __init__(self, p):
            super().__init__(f'count by parts[{p}]', True); self.block = True; self.p = p; self.n = 1; self.data = {}
            self.times = []; self.law = None; self.sep = None; self.mode = 'parts'
        def count(self, Q, until):
            from .partition import count_by_parts, count_by_interface
            if self.mode == 'interface': return count_by_interface(spec, Q, until)
            return count_by_parts(spec, Q, until, separator=self.sep)
        def step(self, until):
            from .partition import count_by_parts, multiplicative_conjecture, local_types, NotApplicable
            from .concepts import name_anything as _name
            prog = 0.0
            if self.law is None:                                   # check the product rule against brute force
                agree = 0
                for n in range(1, 8):
                    if time.time() > until: break
                    Q = dict(P, **{self.p: n}); r = answer(spec, Q, min(3.0, max(0.5, until - time.time())))
                    if r['status'] != 'done': break
                    try: c, _ = count_by_parts(spec, Q, time.time() + 10)
                    except NotApplicable: self.finished = True; return 0.0
                    except TimeoutError: break
                    if c != r['value']:
                        lines.append(f'  Counting by parts disagrees with brute force at {self.p} = {n}: the product rule is rejected here')
                        self.law = False; self.finished = True; return 0.0
                    agree += 1
                if agree >= 2:
                    self.law = True
                    _name(library, 'law: independent parts multiply', 'law', 'the count of a problem split into parts that share no '
                                  'open constraint is the product of the parts\' counts', origin=spec.name, evidence=f'agreed with brute force on {agree} sizes',
                                  type='Law', facts=agree, size=2)
                    lines.append(f'  Counting by parts: the product rule agreed with brute force on {agree} sizes (named as a law)')
                else: return 0.0
            while time.time() < until and self.n <= P[self.p]:
                Q = dict(P, **{self.p: self.n}); t1 = time.time()
                try: c, nodes = self.count(Q, until)
                except TimeoutError:
                    reg.emit('cost blow-up', dict(param=self.p, size=self.n, times=list(self.times)), origin='count by parts'); break
                except NotApplicable: self.finished = True; break
                self.data[self.n] = c; self.times.append((self.n, time.time() - t1)); prog += 0.1
                if self.n == P[self.p]:
                    cands.append(('exact-structure', c, f'counted exactly by parts at the stated size ({nodes} branch nodes); the product rule '
                                                      'was checked against brute force on small sizes'))
                    self.finished = True; break
                self.n += 1
            if len(self.data) >= 4:
                from .partition import factor as _factor
                fs = [_factor(v) for v in self.data.values() if isinstance(v, int) and v > 1]
                if fs and all(max(f) < 1000 for f in fs):
                    reg.emit('product structure', dict(counts=dict(self.data), param=self.p), origin='exact counts by parts')
            if len(self.data) >= 4 and not self.finished:
                def types_at(n):
                    c_ = spec.cond_term
                    if c_.op != 'forall': return None
                    try: return local_types(list(TM.fast(c_.args[1])(dict(P, **{self.p: n}))))
                    except Exception: return None
                mlog = []
                pred = multiplicative_conjecture(self.data, types_at, P[self.p], mlog)
                lines.extend(mlog)
                if pred is not None:
                    cands.append(('pattern', pred, 'multiplicative conjecture: each prime\'s exponent is a sum over local types of positions, '
                                                   f'fitted on the exact counts at sizes {sorted(self.data)} and checked on the last'))
            if self.n > P[self.p]: self.finished = True
            return prog
        def table(self, K, sl, cur):
            pr = SC.fit_growth(self.times)
            t_full = sum(pr(n) for n in range(self.n, P[self.p] + 1)) if pr else None
            g_exact = SC.gain_table(K, sl, 4, cur, 0.6, t_full if t_full is not None else 3 * sl, step=True)
            t4 = sum(pr(n) for n in range(self.n, max(self.n, 5) + 1)) if pr else 2 * sl
            g_pat = SC.gain_table(K, sl, 3, cur, 0.4, t4, step=True)
            return [max(a, b) for a, b in zip(g_exact, g_pat)]
    class ObligationT(Task):
        # V114: meet the obligations that the witnesses state, by constructions composed from verbs (learned order)
        def __init__(self): super().__init__('obligations', False); self.block = True
        def step(self, until):
            from .construct import work
            def set_counter(sep, name):
                for t in tasks:
                    if isinstance(t, CountT):
                        if sep == 'interface': t.mode = 'interface'
                        else: t.sep = sep; t.mode = 'parts'
                        t.finished = False
                lines.append(f'  Counting now uses: {name}')
            ctx = dict(spec=spec, P=P, log=lines, library=library, set_counter=set_counter)
            cands.extend(work(ctx, reg, until)); self.runs += 1
            if not reg.open_obligations(): self.finished = True
            return 0.0
        def table(self, K, sl, cur):
            if not reg.open_obligations(): return [0.0] * (K + 1)
            return SC.gain_table(K, sl, 3, cur, 0.5, 2 * sl, step=True)
    class SymT(Task):
        # V113 B: symmetry found automatically; orbit languages under several subgroups (V81-V89)
        def __init__(self): super().__init__('symmetry', False); self.block = True
        def step(self, until):
            from .symmetry import symmetry_stage
            slog = []
            for c_ in symmetry_stage(spec, P, until, slog): cands.append(c_[:3])
            lines.extend(slog); self.finished = True; self.runs += 1
            return 0.0
        def table(self, K, sl, cur):
            sr = op_rec('symmetry'); pp = (sr['payoffs'] + 1) / (sr['attempts'] + 3)
            return SC.gain_table(K, sl, 2, cur, pp, 3 * sl, step=True)
    class WitnessT(Task):
        def __init__(self): super().__init__('witness', False); self.block = True
        def step(self, until):
            n0 = len(cands); witness_stage(until); self.finished = True; self.runs += 1
            return 0.0
        def table(self, K, sl, cur):
            wr = op_rec('witness naming'); pp = (wr['payoffs'] + 1) / (wr['attempts'] + 2)
            # cost model: witness naming lists the same small sizes the small-case task measured, then scores a template
            sm = [t for t in tasks if isinstance(t, SmallT)]
            meas = sum(dt for v_, dt in (sm[0].times if sm else []) if dt < 60)
            t_pay = 1.5 * meas + 5 if meas else 6 * sl
            return SC.gain_table(K, sl, 3, cur, pp, t_pay, step=True)
    class FullT(Task):
        def __init__(self): super().__init__('full', False); self.block = True
        def step(self, until):
            full_stage(until); self.runs += 1
            if self.runs >= 3: self.finished = True
            return 0.0
        def table(self, K, sl, cur):
            sched = next((e for e in library if e.get('level') == 'schedule' and e.get('key') == key), None)
            w = sched['wins'] if sched else {'full': 1.0, 'small': 1.5}
            if sched is None:
                default_full = spec.kind in ('max', 'min') and space_kind == 'Subsets'
                w = {'full': 3.0 if default_full else 1.0, 'small': 1.0 if default_full else 1.5}
            pp = w['full'] / (w['full'] + w['small'])
            return SC.gain_table(K, sl, 4 if spec.kind in ('max', 'min') else 3, cur, pp, 4 * sl)
    obl_task = ObligationT()
    if next((e for e in library if e.get('level') == 'schedule' and e.get('key') == key), None) is None:
        default_full = spec.kind in ('max', 'min') and space_kind == 'Subsets'
        library.append(dict(level='schedule', key=key, origin='schedule:' + key,
                            wins={'full': 3.0 if default_full else 1.0, 'small': 1.0 if default_full else 1.5}))
    tasks = []
    if not done_exact():
        tasks.append(DirectT())
        if spec.kind in ('count', 'max', 'min', 'sum', 'value', 'exists'):
            nps = spec.numeric_params()
            for p_ in nps:
                for mode in ('others_actual', 'others_small'):
                    if mode == 'others_small' and len(nps) == 1: continue
                    tasks.append(SmallT(p_, mode))
        try: Sx = spec.space(P)
        except Exception: Sx = None
        if spec.kind in ('min', 'max') and isinstance(Sx, (Subsets, SP.Functions)):
            tasks.append(WitnessT())
            try:                                            # the symmetry detector emits a witness; the obligation acts on it
                from .symmetry import find_symmetries
                Pd, Sd = P, Sx
                gsize = len(Sx.ground) if isinstance(Sx, Subsets) else len(Sx.domain)
                if gsize > 400 and spec.numeric_params():   # a large instance: detect on a small one of the same family
                    Pd = dict(P, **{spec.numeric_params()[0]: 6}); Sd = spec.space(Pd)
                if (len(Sd.ground) if isinstance(Sd, Subsets) else len(Sd.domain)) <= 400:
                    sy = find_symmetries(spec, Pd, Sd, random.Random(4))
                    if sy: reg.emit('symmetry', dict(maps=[n for n, _ in sy], detected_at=Pd), origin='symmetry detector')
            except Exception: pass
        try:                                                # the interaction graph emits a near-split witness
            from .general import interaction_profile
            prof0 = interaction_profile(spec, P)
            if prof0 and (prof0['components'] > 1 or (prof0['spectral_gap'] is not None and prof0['spectral_gap'] < 0.05)):
                reg.emit('near split', dict(param=(spec.numeric_params() or [None])[0], components=prof0['components'], gap=prof0['spectral_gap']), origin='interaction graph')
        except Exception: pass
        if spec.kind == 'count' and isinstance(Sx, Subsets) and getattr(Sx, 'k', None) is None and spec.numeric_params():
            try:
                from .partition import Counter, NotApplicable
                Counter(spec, dict(P, **{spec.numeric_params()[0]: 1}), time.time() + 2)
                tasks.append(CountT(spec.numeric_params()[0]))
            except Exception: pass
        if spec.kind in ('max', 'min', 'count', 'exists'): tasks.append(FullT())
    tasks.append(obl_task)
    # the discovery column: its own share, from its own record (named ideas found per attempt)
    dr_ = op_rec('necessary information'); disc_share = min(0.12, max(0.03, 0.06 * (1 + dr_['payoffs']) / (1 + 0.5 * dr_['attempts'])))
    answer_end = end(0.97 - disc_share)
    stats = {t.name: dict(gain=0.0, seconds=0.0, tries=0) for t in tasks}
    planner = SC.Planner(os.path.join(os.path.dirname(os.path.abspath(__file__)), '_plans')) if tasks else None
    if planner: os.makedirs(os.path.join(os.path.dirname(os.path.abspath(__file__)), '_plans'), exist_ok=True)
    plan_used = 0; v94_used = 0; consumed = {}; v20_notes = []; rule_notes = []; arm = {'planner': [0.0, 0.0], 'v94': [0.0, 0.0]}
    while tasks and time.time() < answer_end and not done_exact():
        if obl_task.finished and reg.open_obligations(): obl_task.finished = False
        active = [t for t in tasks if not t.finished]
        if not active: break
        remaining = answer_end - time.time(); sl = max(2.0, remaining / 12); K = min(12, max(1, int(remaining / sl)))   # the plan covers all the time left
        cur = level_now()
        G = [t.table(K, sl, cur) for t in active]
        # V20 (estimated): an escalation is planned only if the plain route is predicted to cost more than the time
        # left, or to reach a lower evidence level than the escalation could
        plain_t = [t for t in active if t.plain and isinstance(t, SmallT)]
        for i, t in enumerate(active):
            if not t.plain and plain_t:
                tp = SC.time_to_terms(len(plain_t[0].seq), plain_t[0].need, plain_t[0].v, plain_t[0].predictor(), cap=1e7)
                if tp is not None and tp < remaining and (4 if isinstance(t, FullT) else 3) <= 3:
                    G[i] = [g * 0.3 for g in G[i]]
                    note = f'{t.name}: the plain route is estimated to need {tp:.0f} s of {remaining:.0f} s, so the escalation was weighted down (estimated, V20)'
                    if note.split(':')[0] not in [n.split(':')[0] for n in v20_notes]: v20_notes.append(note)
        # A1/A2 (V76, V91, V65, V98): witness rules boost, escalate or (on a certificate) eliminate tasks
        from .general import apply_rules
        G = apply_rules(lines, [t.name for t in active], G, rule_notes)
        if planner and planner.ok: planner.ask(K, G)
        if os.environ.get('PSOLVE_SCHED_DEBUG'): print('SCHED', [t.name for t in active], [g[-1] for g in G], [g[3] if len(g) > 3 else None for g in G], cur, file=sys.stderr)
        res = planner.poll() if planner else None
        pick = None; dur = sl; picked_by = 'v94'
        if res and res.get('gen', 0) >= planner.gen - 1 and res.get('alloc') and len(res['alloc']) == len(active):
            alloc = res['alloc']
            # threshold tasks (they pay only once their whole cost is spent) run first; anytime tasks absorb what is left
            order = sorted(range(len(active)), key=lambda i: (isinstance(active[i], FullT), -(G[i][min(alloc[i], K)] / max(1, alloc[i])) if alloc[i] else 1))
            for i in order:
                if alloc[i] > consumed.get((res['gen'], active[i].name), 0):
                    pick = active[i]; consumed[(res['gen'], pick.name)] = consumed.get((res['gen'], pick.name), 0) + 1
                    if pick.block: dur = alloc[i] * sl                 # a task that cannot resume gets its whole allocation
                    break
            if pick: plan_used += 1; picked_by = 'planner'
        if pick is None:
            # the V94 rule, over the tasks predicted able to pay within the time left (all of them if none is)
            hopeful = [t.name for i, t in enumerate(active) if max(G[i]) > 0]
            if not hopeful:
                lines.append('  No task is predicted to pay in the time left: the rest goes to discovery'); break
            choice = SC.v94_choice(stats, srng, hopeful)
            pick = next(t for t in active if t.name == choice); v94_used += 1
            if pick.block: dur = 4 * sl
        before = level_now(); t1 = time.time()
        try: prog = pick.step(min(answer_end, time.time() + dur))
        except Exception as e:
            lines.append(f'  {pick.name}: stopped by an error {e!r}'[:200]); pick.finished = True; prog = 0.0
        dt = time.time() - t1; pick.used += dt
        st = stats[pick.name]; st['tries'] += 1; st['seconds'] += dt; st['gain'] += max(0, level_now() - before) + prog
        g_ = max(0, level_now() - before) + prog
        arm[picked_by][0] += g_; arm[picked_by][1] += dt
        if all(t.finished for t in tasks): break
    if planner:
        planner.poll(); planner.close()
    left = end(0.97) - time.time()
    lines.append('Time allocation (V111): ' + '; '.join(f'{t.name} {t.used:.1f} s, gain {stats[t.name]["gain"]:.2f}' for t in tasks) +
                 f'. Slices chosen by the planner {plan_used}, by the V94 rule {v94_used}; planner CPU {planner.cpu if planner else 0:.2f} s'
                 + (f'; {left:.0f} s left over, given to discovery' if left > 5 else ''))
    lines.extend('  ' + n for n in v20_notes)
    lines.extend('  Witness rule: ' + n for n in rule_notes)
    # the planner's own control arm: gain per second of the slices it chose, against those the V94 rule chose; its
    # CPU time is charged to it (V76: bookkeeping can eat the saving)
    pr_rate = arm['planner'][0] / max(1e-3, arm['planner'][1] + (planner.cpu if planner else 0)); v_rate = arm['v94'][0] / max(1e-3, arm['v94'][1])
    if arm['planner'][1] > 0 and arm['v94'][1] > 0:
        pa = op_rec('planner vs V94'); pa['attempts'] += 1
        if pr_rate > v_rate: pa['payoffs'] += 1
        lines.append(f'  Planner against the V94 rule (planner CPU charged): {pr_rate:.3f} against {v_rate:.3f} evidence per second; record {pa["payoffs"]} of {pa["attempts"]}')
    # V77 control arm: each escalation that ran is compared with what the plain route achieved
    def lvl_of(pred): return max((SC.LEVEL.get(c[0], 0) for c in cands if pred(c)), default=0)
    plain_lvl = lvl_of(lambda c: 'witness template' not in c[2] and 'learn' not in c[2] and 'local search' not in c[2] and 'probing' not in c[2])
    for t in tasks:
        if not t.plain and t.runs:
            esc_lvl = lvl_of(lambda c: ('witness template' in c[2]) if isinstance(t, WitnessT) else ('learn' in c[2] or 'local search' in c[2] or 'probing' in c[2]))
            r_ = op_rec(f'{t.name} vs plain')
            if esc_lvl > plain_lvl: r_['payoffs'] += 1; verdict = 'won'
            else: r_['losses'] = r_.get('losses', 0) + 1; verdict = 'did not beat'
            r_['attempts'] += 1
            lines.append(f'  Control arm (V77): {t.name} {verdict} the plain route at equal cost (levels {esc_lvl} against {plain_lvl}); record {r_["payoffs"]} won, {r_.get("losses", 0)} not')
    for t in tasks:
        if isinstance(t, FullT) and t.runs:
            sched = next((e for e in library if e.get('level') == 'schedule' and e.get('key') == key), None)
            if sched is None:
                default_full = spec.kind in ('max', 'min') and space_kind == 'Subsets'
                sched = dict(level='schedule', key=key, origin='schedule:' + key,
                             wins={'full': 3.0 if default_full else 1.0, 'small': 1.0 if default_full else 1.5}); library.append(sched)
    w = (next((e for e in library if e.get('level') == 'schedule' and e.get('key') == key), None) or {}).get('wins', {'full': 1.0, 'small': 1.0})
    marks = {}
    # V109 · necessary information and naming anything: sufficient summaries, indispensable conditions, invariants
    from .concepts import stage as concept_stage, name_anything
    clog = []
    # V113 · the structural profile (E5), interaction graph (E3), implications (F1), intermediate questions (F3) and the
    # constants (H2, H3, H4), in the discovery column
    try:
        from . import general as GN
        alog = []
        prof = GN.interaction_profile(spec, P)
        if prof:
            alog.append('Structural profile: ' + ', '.join(f'{k} {v}' for k, v in prof.items() if k != 'suggestions'))
            for sgg in prof['suggestions']: alog.append(f'  Interaction graph suggests: {sgg}')
            library.append(dict(level='profile', origin=spec.name, **{k: v for k, v in prof.items()}))
        nps_a = spec.numeric_params()
        if nps_a and time.time() < end(0.95):
            GN.implications(spec, P, nps_a[0], min(end(0.95), time.time() + 5), alog)
            GN.intermediate_questions(spec, P, nps_a[0], min(end(0.95), time.time() + 5), alog)
            def ans_at(Q, sec):
                r_ = answer(spec, Q, sec); return r_['value'] if r_['status'] == 'done' else None
            ca = GN.constants_analysis(spec, P, ans_at, min(end(0.96), time.time() + 12), alog)
            if ca.get('merged'): name_anything(library, f'{spec.name}: merged constant {ca["merged"]}', 'merged constant', str(ca['merged']), origin=spec.name, type='Int', facts=9, size=2)
        clog.extend(alog)
    except Exception as e:
        clog.append(f'Structural analysis stopped: {e!r}'[:160])
    try: concept_stage(spec, P, end(0.97), library, clog)     # V111: the discovery column, plus any time left over
    except Exception as e: clog.append(f'Necessary information: stopped by an error {e!r}'[:200])
    # V110 · reformulation: the named ideas restate the problem, which is searched again
    from . import reformulate as RF
    rlog = []
    nps_ = spec.numeric_params()
    if nps_ and spec.kind in ('count', 'max', 'min', 'exists', 'forall'):
        try:
            if not any(c[0] == 'exhaustive' for c in cands):
                v = RF.drop_redundant(spec, P, nps_[0], library, min(end(0.985), time.time() + 6), rlog)
                if v is not None:
                    r2 = RF._answer_small(v, P, end(0.99), cap=10 ** 7)
                    if r2 is not None:
                        cands.append(('pattern', r2[0], 'evaluated exactly in a restated form (redundant conditions dropped); the restated '
                                                        'form agreed with the original on every small case checked'))
            RF.summary_table(spec, P, nps_[0], library, min(end(0.99), time.time() + 4), rlog)
            cands.extend(RF.template_candidates(spec, P, nps_[0], library, min(end(0.995), time.time() + 3), rlog))
        except Exception as e:
            rlog.append(f'Reformulation stopped: {e!r}'[:200])
    clog.extend(rlog)
    if any(e.get('level') == 'certificate' and e.get('kind') == 'lost information' and e.get('origin') == spec.name for e in library):
        reg.emit('insufficient information', dict(param=(spec.numeric_params() or [None])[0]), origin='necessary information')
    if reg.open_obligations() and time.time() < end(0.99):
        from .construct import work
        olog = []
        cands.extend(work(dict(spec=spec, P=P, log=olog, library=library, set_counter=lambda *a: None), reg, end(0.99)))
        clog.extend(olog)
    wl = reg.report()
    if wl: lines.append('Witnesses (typed; the engine reasons over these):'); lines.extend('  ' + l for l in wl)
    if clog: lines.append('Ideas named from necessary information:'); lines.extend('  ' + l for l in clog)
    if getattr(spec, 'term', None) is not None:          # names given in the encoding itself
        for u in TM.walk(spec.term):
            if u.op == 'named':
                name_anything(library, f'{spec.name}: {u.args[0].args[0]}', 'named in the encoding', TM.show(u.args[1])[:200], origin=spec.name, type='Term')
    lines.append(f'Route record ({key}): {w}')

    # 5 · answer
    if cands:
        top = max(STRENGTH[c[0]] for c in cands)
        same = [c for c in cands if STRENGTH[c[0]] == top]
        best = same[0]
        if spec.kind in ('max', 'min') and best[0] in ('search', 'partial'):   # several search results: take the best value
            nums = [c for c in same if isinstance(c[1], (int, float, Fr))]
            if nums: best = (max if spec.kind == 'max' else min)(nums, key=lambda c: c[1])
        if best[0] == 'pattern':          # several sweeps: prefer the answer most of them agree on
            from collections import Counter
            cnt = Counter(str(norm(c[1])) for c in same); top = cnt.most_common(1)[0][0]
            best = next(c for c in same if str(norm(c[1])) == top)
            if len(cnt) > 1: lines.append(f'Note: the patterns disagree: {dict(cnt)}')
        # V113: a maximum that meets a certified upper bound (or a minimum meeting a lower bound) is optimal
        if spec.kind in ('max', 'min') and best[0] in ('search', 'partial') and isinstance(best[1], int):
            for side, val, why in bounds:
                if (spec.kind == 'max' and side == 'upper' and val == best[1]) or (spec.kind == 'min' and side == 'lower' and val == best[1]):
                    best = ('exact-structure', best[1], best[2] + f'; it meets the upper bound from {why}'); break
        rec.update(answer=norm(best[1]), strength=best[0], how=best[2])
        # self-application: credit the operation that produced the kept answer; count the operations that ran
        OPKEYS = [('direct', 'Direct evaluation'), ('verbs relation', 'relation from verbs'), ('families', 'No description in the library fits'),
                  ('build', 'Build result'), ('witness naming', 'Witness naming'), ('local search', 'local search'),
                  ('probing', 'Probing:'), ('naming', 'Named object'), ('cegar', 'Learning constraints'),
                  ('necessary information', 'Ideas named from necessary information'), ('reformulation', 'Reformulation'),
                  ('conjecture', 'Conjecture')]
        text = '\n'.join(lines)
        for op, key in OPKEYS:
            if key in text and op != 'witness naming': op_rec(op)['attempts'] += 1
        h = best[2]
        paid = ('symmetry' if 'orbit language' in h else 'reformulation' if 'restated form' in h or 'named template' in h else 'conjecture' if 'conjecture' in h else
                'direct' if 'evaluated exhaustively' in h else 'witness naming' if 'witness template' in h else
                'verbs relation' if 'relation from verbs' in h else 'build' if ' then ' in h else
                'cegar' if 'learned from failures' in h or 'learning constraints' in h else 'probing' if 'probing' in h else
                'local search' if 'local search' in h else 'families' if best[0] == 'pattern' else None)
        if paid: op_rec(paid)['payoffs'] += 1
        steps = sorted({op for op, key in OPKEYS if key in text}, key=lambda op: text.find(dict(OPKEYS)[op]))
        # necessary information applied to the engine itself: which of its steps supported the kept answer? A step
        # whose result is the only support is indispensable for this answer; steps that ran without support are not
        def op_of(c):
            h = c[2]
            return ('direct' if 'evaluated' in h else 'witness naming' if 'witness template' in h else
                    'verbs relation' if 'relation from verbs' in h else 'build' if ' then ' in h else
                    'cegar' if 'learned from failures' in h or 'learning constraints' in h else 'probing' if 'probing' in h else
                    'local search' if 'local search' in h else 'unbounded' if 'level search' in h or 'sum-of-squares' in h else 'families')
        support = sorted({op_of(c) for c in cands if str(norm(c[1])) == str(norm(best[1]))})
        indisp = support if len(support) == 1 else []
        for op in steps:
            if op not in support and op != 'direct': op_rec(op)['unsupporting'] = op_rec(op).get('unsupporting', 0) + 1
        lines.append(f'Self-record: the answer was supported by {support}' + (f'; indispensable step: {indisp[0]}' if indisp else '; no single step was indispensable'))
        library.append(dict(level='trace', origin=f'trace:{spec.name}', key=f'{spec.kind}/{space_kind}', steps=steps, paid=paid,
                            supported_by=support, indispensable=indisp))
        lines.extend(name_procedures(library))
        ops = next((e for e in library if e.get('level') == 'ops'), None)
        if ops:
            never = [o for o, r in ops['record'].items() if r['attempts'] >= 6 and r['payoffs'] == 0]
            if never: lines.append('Self-record: operations that have never paid in 6+ attempts (given less time): ' + ', '.join(never))
        bi = next(i for i, c in enumerate(cands) if c is best)
        h_ = best[2]                                  # credit the route that produced the kept answer, by its strength
        which = 'full' if any(k_ in h_ for k_ in ('learn', 'local search', 'probing', 'search over')) else 'small'
        if which in w: w[which] = round(w[which] + STRENGTH[best[0]] / max(STRENGTH.values()), 3)
        lines.append(f'ANSWER: {short(best[1])}   [evidence: {best[0]}; {best[2]}]')
    else:
        rec.update(answer=None, strength=None); lines.append('ANSWER: none found')
    mine = sorted([e for e in library if e.get('level') == 'name' and e.get('origin') == spec.name], key=lambda e: -e.get('score', 0))
    if mine: lines.append('Named in this run (ranked by compression): ' + '; '.join(f'{e["name"].split(": ", 1)[-1]} [{e["kind"]}, score {e["score"]}]' for e in mine[:6]))
    shutdown()
    rec['seconds'] = round(time.time() - t0, 1)
    if library_path:
        json.dump(library, open(library_path, 'w', encoding='utf-8'), indent=0)
    return rec, '\n'.join(lines)

def _lcs(a, b):
    T = [[[] for _ in range(len(b) + 1)] for _ in range(len(a) + 1)]
    for i in range(len(a) - 1, -1, -1):
        for j in range(len(b) - 1, -1, -1):
            T[i][j] = [a[i]] + T[i + 1][j + 1] if a[i] == b[j] else max(T[i + 1][j], T[i][j + 1], key=len)
    return T[0][0]

def name_procedures(library):
    """Self-application: the engine's own traces are data. When two problems were solved by step sequences that
    share a common pattern (anti-unification of the step lists: their longest common subsequence, ending in the step
    that paid), the pattern is named as a procedure, with its instances."""
    out = []; traces = [e for e in library if e.get('level') == 'trace' and e.get('paid')]
    if len(traces) < 2: return out
    new = traces[-1]
    for old in traces[:-1]:
        if old['paid'] != new['paid'] or old['origin'] == new['origin']: continue
        pat = _lcs(old['steps'], new['steps'])
        if new['paid'] not in pat: continue
        pat = pat[:pat.index(new['paid']) + 1]              # the pattern up to the step that paid
        if len(pat) < 2: continue
        nm = 'procedure: ' + ' -> '.join(pat)
        e = next((x for x in library if x.get('level') == 'procedure' and x.get('name') == nm), None)
        if e is None:
            e = dict(level='procedure', name=nm, origin=nm, steps=pat, instances=[], type='Op(Problem -> Answer)'); library.append(e)
            from .concepts import name_anything
            name_anything(library, nm, 'procedure', ' -> '.join(pat), origin='the engine\'s own traces', type='Op(Problem -> Answer)', facts=2, size=len(pat))
            out.append(f'Self-application: named "{nm}" from the traces of {old["origin"][6:]} and {new["origin"][6:]}')
        for o in (old['origin'][6:], new['origin'][6:]):
            if o not in e['instances']: e['instances'].append(o)
        break
    return out

def _type_of(nm):
    if nm.get('kind') == 'requirement family': return f'Func({nm.get("index")}: ground, Set(ground))'
    if nm.get('kind') == 'forbidden family': return f'Rel({", ".join(nm.get("index") or [])}: ground)'
    return 'Term'

def abstract_level2(entry, library):
    """Level 2: compare a newly named family with the named families of other problems (anti-unification after
    simplification). A shared template with holes becomes a named level-2 object listing its instances."""
    from . import termverbs as V, terms as TM
    out = []
    if entry.get('template') is None or entry.get('procedure') != 'requirement family': return out
    try: mine = V.family_term(entry['index'], 'ground', entry['template'])
    except Exception: return out
    for other in [e for e in library if e.get('level') == 1 and e.get('procedure') == entry['procedure'] and e.get('template')]:
        if other['origin'].split(':')[0] == entry['origin'].split(':')[0]: continue
        try:
            theirs = V.family_term(other['index'], 'ground', other['template'])
            T, holes, frac = V.compare(mine, theirs, free_a=(entry['index'], '__e', 'ground'), free_b=(other['index'], '__e', 'ground'))
        except Exception: continue
        if T.op == 'hole': continue                      # nothing shared at the top: no common abstraction
        shape = TM.show(T)
        l2 = next((e for e in library if e.get('level') == 2 and e.get('shape') == shape), None)
        if l2 is None:
            l2 = dict(level=2, shape=shape, procedure=entry['procedure'], instances=[other['origin']],
                      procedure_name='hitting set over an incidence relation: choose at least one element from every set '
                                     'of a family {e : R(e, i)}, one set per index i' if entry['procedure'] == 'requirement family' else None,
                      type='Op(Rel(ground, index) -> Problem)',
                      name='family of sets defined by a relation R(x, i)' if len(holes) == 1 else f'abstract family ({len(holes)} holes)',
                      origin='level2:' + shape)
            library.append(l2)
        if entry['origin'] not in l2['instances']: l2['instances'].append(entry['origin'])
        out.append(f'Level 2: {entry["origin"]} and {other["origin"]} share the template {shape}; '
                   f'named "{l2["name"]}", now with instances {l2["instances"]}')
    return out

def _try_ok(spec, x, P):
    try: return bool(spec.holds(frozenset(x), P))
    except Exception: return False

def _full_stage_body(spec, P, win_end, rng, emit, library=()):
    """Stage 4, run inside its own process so that no call into the encoding can run past the deadline.
    The operations cooperate: local search supplies a valid set, probing supplies constraints, and the learning
    loop starts from both."""
    win_start = time.time()
    win_at = lambda f: win_start + (win_end - win_start) * f
    st = {}
    try: S = spec.space(P)
    except Exception as e:
        emit('line', f'Could not build the objects at full size: {e!r}'); return
    kind = spec.kind
    subset_free = isinstance(S, Subsets) and S.k is None
    sis = size_is_score(spec, P, S, rng) if kind in ('max', 'min') else True
    incumbent = None
    # (a) a quick local search, for a valid set to start from
    if kind in ('max', 'min'):
        ls = local_search(spec, P, S, kind, win_at(0.15), rng)
        st['quick_local_search'] = dict(value=short(ls['value']))
        if ls['value'] is not None:
            incumbent = ls['witness']; emit('cand', ('search', ls['value'], 'local search on the typed objects'))
            emit('line', f'Quick local search: {short(ls["value"])}')
    # (b) direction of the condition, and probing of small sets for forbidden configurations
    direction = monotonicity(spec, P, S, rng, win_at(0.2)) if subset_free else None
    st['monotone'] = direction
    forb = None
    if isinstance(S, Subsets) and (direction == 'down' or kind in ('count', 'exists') or S.k is not None):
        info = learn_forbidden(spec, P, S, win_at(0.45), max_size=4, rng=rng)
        forb = info.get('forbidden'); st['probes'] = info.get('probes')
        if forb is not None:
            good, cex = explain_check(spec, P, S, forb, win_at(0.5), rng)
            st['forbidden_sets'] = len(forb); st['explains'] = good
            emit('line', f'Probing: {len(forb)} minimal forbidden sets of sizes {sorted({len(f) for f in forb})} '
                         f'(complete up to size {info.get("max_size_probed")}); they {"explain" if good else "do not fully explain"} the condition on samples')
            if good and getattr(spec, 'term', None) is not None:      # name what probing found, as for learned facts
                from .naming import name_family
                plog = []
                t1 = time.time()
                nm = name_family(spec, P, S, [('not_all', F) for F in forb[:60]], lambda x: _try_ok(spec, x, P), win_at(0.55), plog)
                if nm:
                    gen = time.time() - t1; probe = t1 - win_start
                    nm['promotion'] = dict(learn_seconds=round(probe, 3), facts_learned=len(forb), generate_seconds=round(gen, 3),
                                           instances=len(nm['instances']), promoted=gen < probe)
                else:
                    emit('certificate', (f'{spec.name}:naming from probing', plog[-1] if plog else 'no anchor matched'))
                for l in plog: emit('line', 'Naming: ' + l)
                if nm:
                    emit('line', f'Named object {nm["name"]} ({nm["kind"]}) from the probed sets: {nm["definition"]}; evidence {nm["evidence"]}')
                    emit('named', dict(name=nm['name'], kind=nm['kind'], definition=nm['definition'], evidence=nm['evidence'],
                                       procedure=nm['kind'], status='named from probing', template=nm.get('template'),
                                       index=nm.get('index'), composition=nm.get('composition'),
                                       promotion=nm.get('promotion'), type=_type_of(nm)))
            if good and (kind in ('count', 'exists') or not subset_free):
                res = cpsat(spec, P, S, forb, kind, max(1, win_at(0.95) - time.time()), sis)
                st['exact'] = {k: short(v) for k, v in res.items()}
                if res.get('status') in ('optimal', 'done') and res.get('value') is not None:
                    emit('cand', ('exact-structure', res['value'], 'exact solver on the structure learned by probing (it explained every sample)'))
                    emit('line', f'Exact solve on the learned structure: {short(res["value"])}')
                    emit('st', st); return
    # (c) learn the rest of the constraints from failed candidates, starting from the probed ones and the incumbent
    if subset_free and kind in ('max', 'min') and sis and (kind, direction) in (('max', 'down'), ('min', 'up')):
        seed = [('not_all', f) for f in (forb or [])] if direction == 'down' else []
        # V113 · E4: a certified upper bound from irreducible interactions: disjoint minimal forbidden sets each lose
        # at least one element, so the maximum is at most |E| - (number of disjoint forbidden sets)
        if kind == 'max' and direction == 'down' and forb:
            used = set(); pack = 0
            for f in sorted(forb, key=len):
                if not (set(f) & used): used |= set(f); pack += 1
            emit('bound', ('upper', len(S.ground) - pack, f'{pack} disjoint minimal forbidden sets each lose an element'))
            emit('line', f'Bound from irreducible interactions: at most {len(S.ground) - pack} ({pack} disjoint minimal forbidden sets)')
        # V113 · C: window cuts as constraints for the exact solver (V85, V93), and B: the best symmetric object as a hint
        if kind == 'max' and direction == 'down' and spec.numeric_params():
            try:
                from .symmetry import window_cuts, symmetry_stage
                import tempfile, hashlib, pickle
                pn = spec.numeric_params()[0]
                ck = os.path.join(tempfile.gettempdir(), 'psolve_struct_' + hashlib.sha1((spec.path + repr(sorted(P.items()))).encode()).hexdigest() + '.pkl')
                if os.path.exists(ck):                      # computed by an earlier block of this stage: reuse it
                    wc, wlog, slog_c = pickle.load(open(ck, 'rb'))
                    seed = seed + wc
                    raise StopIteration

                def small_opt(k):
                    Qk = dict(P, **{pn: k}); Sk = spec.space(Qk)
                    if Sk.size() > 70000: return None
                    return max((spec.val(x, Qk) for x in Sk if spec.holds(x, Qk)), default=None)
                wc, wlog = window_cuts(spec, P, pn, win_at(0.55), small_opt)
                for l in wlog: emit('line', l)
                if wc:
                    seed = seed + wc
                    ub_line = [l for l in wlog if 'upper bound' in l]
                    import re as _re
                    mm = _re.search(r'upper bound (\d+)', ' '.join(wlog))
                    if mm: emit('bound', ('upper', int(mm.group(1)), 'window cuts (heredity checked on samples)'))
                slog = []; sc = symmetry_stage(spec, P, win_at(0.6), slog)
                for c_ in sc: emit('cand', c_[:3])
                for l in slog: emit('line', l)
                try: pickle.dump((wc, wlog, slog), open(ck, 'wb'))
                except Exception: pass
            except StopIteration:
                pass
            except Exception as e:
                emit('line', f'Window cuts and symmetry: stopped ({e!r})'[:160])
        name_log = []
        hook = None
        if getattr(spec, 'term', None) is not None:
            from .naming import name_family
            okf = lambda x: _try_ok(spec, x, P)
            cg_start = time.time()
            def hook(cuts):
                # promotion rule, measured: the named family becomes an operation (and is offered to later problems)
                # only if generating its instances cost less than learning them one failure at a time
                t1 = time.time()
                r = name_family(spec, P, S, cuts, okf, min(win_at(0.92), time.time() + (win_end - win_start) * 0.25), name_log)
                t2 = time.time()
                if r:
                    learn = t1 - cg_start; gen = t2 - t1
                    per_fact = learn / max(1, len(cuts))
                    r['promotion'] = dict(learn_seconds=round(learn, 3), facts_learned=len(cuts), generate_seconds=round(gen, 3),
                                          instances=len(r['instances']),
                                          promoted=gen < per_fact * len(r['instances']))
                else:
                    emit('certificate', (f'{spec.name}:naming', name_log[-1] if name_log else 'no anchor matched'))
                return r
        reused = None
        if getattr(spec, 'term', None) is not None:
            from .naming import apply_procedure
            want = 'requirement family' if direction == 'up' else 'forbidden family'
            # procedures ordered by their own record: proofs they enabled and uses, less the times they did not fit
            procs = [e for e in library if e.get('procedure') == want and e.get('level') == 1 and not e.get('built_by')
                     and ((e.get('promotion') or {}).get('promoted', True) or e.get('payoff', 0) > 0)]
            # level 2 used for matching: if this problem's own family has the shape of a stored level-2 object,
            # the procedures of that object's instances are tried first (transport through the shared template)
            first = set()
            try:
                from .naming import anchors_up, template_up
                from . import termverbs as V
                for v, D, body in anchors_up(spec)[:2]:
                    idx, Tn, _ = template_up(spec, P, list(S.ground), v, D, body)
                    mine = V.family_term(v, 'ground', Tn.template)
                    for l2 in [e for e in library if e.get('level') == 2]:
                        for inst in l2['instances']:
                            other = next((e for e in library if e.get('origin') == inst and e.get('template')), None)
                            if not other: continue
                            Tm, holes, _ = V.compare(mine, V.family_term(other['index'], 'ground', other['template']),
                                                     free_a=(v, '__e', 'ground'), free_b=(other['index'], '__e', 'ground'))
                            if TM.show(Tm) == l2['shape']:
                                first.update(l2['instances'])
                                emit('line', f'Level 2: this problem\'s family {TM.show(mine)[:80]} matches "{l2["name"]}" '
                                             f'(shape {l2["shape"]}); its instances\' procedures are tried first')
                                break
                    if first: break
            except Exception:
                pass
            # net value (amortised): saved minus cost, then the payoff record
            for proc in sorted(procs, key=lambda e: (e['origin'] not in first, -(e.get('saved_seconds', 0) - e.get('cost_seconds', 0)),
                                                     -(2 * e.get('payoff', 0) + e.get('uses', 0) - e.get('misfits', 0)))):
                reused = apply_procedure(spec, P, S, proc, lambda x: _try_ok(spec, x, P), win_at(0.4), name_log)
                if reused: break
                emit('misfit', proc['origin'])
        if reused:
            seed = seed + [c for c in reused['instances'] if c not in set(seed)]
            emit('named', dict(name=reused['name'], kind=reused['kind'], definition=reused['definition'],
                               evidence=reused['evidence'], reused_from=reused['reused_from'],
                               procedure=reused['kind'], template=reused.get('template'), index=reused.get('index'),
                               composition=reused.get('composition')))
            hook = None
        res = cegar(spec, P, S, kind, direction, win_at(0.92), rng, seed_cuts=seed, incumbent=incumbent, on_cuts=hook)
        if reused and res.get('named') is None: res['named_reused'] = reused
        for l in name_log: emit('line', 'Naming: ' + l)
        if res.get('named'):
            nm = res['named']
            emit('line', f'Named object {nm["name"]} ({nm["kind"]}): {nm["definition"]}; evidence {nm["evidence"]}. '
                         f'It was used as an operation that generated all {len(nm["instances"])} constraints at once.')
            emit('named', dict(name=nm['name'], kind=nm['kind'], definition=nm['definition'], evidence=nm['evidence'],
                               procedure=nm['kind'], rounds=res.get('rounds'), status=res.get('status'),
                               template=nm.get('template'), index=nm.get('index'), composition=nm.get('composition'),
                               promotion=nm.get('promotion'), type=_type_of(nm)))
            if nm.get('promotion'):
                pr = nm['promotion']
                emit('line', f'Promotion rule: learning cost {pr["learn_seconds"]} s for {pr["facts_learned"]} facts; generating '
                             f'{pr["instances"]} instances cost {pr["generate_seconds"]} s; ' + ('promoted to an operation' if pr['promoted'] else 'not promoted'))
        st['cegar'] = {k: short(v) for k, v in res.items()}
        emit('line', f'The condition is monotone ({"subsets" if direction == "down" else "supersets"} of valid sets stayed valid on every sample). '
                     f'Learning constraints from failed candidates: {res.get("rounds")} rounds, {res.get("cuts")} constraints, status {res.get("status")}')
        if res.get('status') == 'optimal':
            emit('cand', ('exact-structure', res['value'], 'exact: no better set satisfies the constraints learned from failures (assumes the monotonicity seen on samples)'))
            emit('line', f'Exact optimum: {res["value"]} (example {short(res["witness"])})')
            emit('st', st); return
        if res.get('value') is not None:
            emit('cand', ('search', res['value'], 'best valid set found while learning constraints (optimality not proved)'))
            emit('line', f'Best valid set while learning: {res["value"]} (optimality not proved)')
    # (d) whatever time is left: more local search
    if kind in ('max', 'min'):
        ls = local_search(spec, P, S, kind, win_end - 0.5, rng)
        if ls['value'] is not None:
            emit('cand', ('search', ls['value'], 'local search on the typed objects'))
            emit('line', f'Local search: best {short(ls["value"])} (example {short(ls["witness"])})')
    emit('st', st)

def _full_child(path, P, win_end, seed, conn, library=()):
    try:
        spec = Spec(path)
        _full_stage_body(spec, P, win_end, random.Random(seed), lambda tag, x: conn.send((tag, x)), library)
    except Exception as e:
        try: conn.send(('line', f'Full-size stage stopped with an error: {e!r}'[:300]))
        except Exception: pass
    try: conn.send(('done', None))
    except Exception: pass

def run_full_stage(path, P, win_end, seed, library=()):
    """Run stage 4 in a separate process; collect what it reports until it finishes or its window closes."""
    import multiprocessing as mp
    ctx = mp.get_context('spawn'); a, b = ctx.Pipe()
    pr = ctx.Process(target=_full_child, args=(path, P, win_end, seed, b, list(library)), daemon=True); pr.start(); b.close()
    got = []
    while True:
        left = win_end + 2 - time.time()
        if left <= 0: break
        if a.poll(min(left, 0.5)):
            try: msg = a.recv()
            except EOFError: break
            if msg[0] == 'done': break
            got.append(msg)
        elif not pr.is_alive(): break
    if pr.is_alive():
        pr.kill(); got.append(('line', 'Full-size stage stopped at the end of its time window.'))
    pr.join(1)
    return got

def main():
    if hasattr(sys.stdout, "reconfigure"): sys.stdout.reconfigure(errors="replace")
    ap = argparse.ArgumentParser(); ap.add_argument('encoding'); ap.add_argument('--budget', type=float, default=600)
    ap.add_argument('--library'); ap.add_argument('--out'); ap.add_argument('--seed', type=int, default=0)
    a = ap.parse_args()
    rec, text = solve(a.encoding, a.budget, a.library, a.seed)
    print(text)
    if a.out:
        json.dump(rec, open(a.out, 'w', encoding='utf-8'), indent=1, default=str)
        open(os.path.splitext(a.out)[0] + '.txt', 'w', encoding='utf-8').write(text + '\n')

if __name__ == '__main__': main()
