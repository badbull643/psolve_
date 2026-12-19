"""V111 · cost-aware time allocation, decided by the engine itself.

Notes it follows: RESEARCH_DIRECTION (full cost accounting), V76 (bookkeeping can eat the saving), V77 (compare every
escalation with plain search at equal cost), V78 (operations carry conditions and costs), V94 (payoff-based sharing),
V20 (certified switching inequality), and the Strand A cost theorem.

1. **Operations are resumable tasks** that run in slices. Time a task does not use goes back to the pool.
2. **Value is measured on one scale:** the evidence level of the best answer (none 0, partial 1, search 2,
   pattern 3, exact-structure 4, exhaustive 5). Discovery (named ideas) is a separate column with its own share.
3. **Costs are predicted from the engine's own measurements:** a geometric fit to the small-case times, for example.
4. **The cost theorem** (in the engine's description language, see COST_THEOREM.md): a certified failure of every
   relation with at most p pieces means the next description needs at least p + 1 pieces, which needs at least
   (p + 1) + s + h terms. With the fitted per-term cost, that is a lower bound on the cost of the next step up.
5. **Allocation is an optimisation problem that the engine solves itself:** maximise the expected evidence gain
   sum_i g_i(k_i) subject to sum_i k_i <= K slices. It is written as a term (`maximum` over tuples of slice counts)
   and evaluated by the engine's own evaluator, in a separate process (the planner). The plan is re-solved as
   measurements arrive (rolling horizon). If the planner is late, the V94 rule chooses the next slice.
6. **V20 switching:** an escalation is planned only when the estimated remaining cost of the plain route exceeds the
   escalation's estimated cost. The bounds are fitted, so decisions are labelled "estimated".
7. **V77 control arm:** at the end, each escalation that ran is compared with what the plain route (direct
   evaluation and small cases) achieved; losses are recorded, and two losses in a row halve its prior.
"""
import math, os, random, time, multiprocessing as mp

LEVEL = {None: 0, 'partial': 1, 'search': 2, 'pattern': 3, 'exact-structure': 4, 'exhaustive': 5}
PLAIN = ('direct', 'small')
ESCALATIONS = ('witness', 'full')

# ---------------------------------------------------------------- cost model and the cost theorem
def fit_growth(points):
    """points: [(size, seconds)]. Fit log(seconds) = a + b * size on the last three points. Returns predictor or None."""
    pts = [(n, t) for n, t in points if t > 1e-4][-3:]
    if len(pts) < 2: return None
    xs = [n for n, _ in pts]; ys = [math.log(t) for _, t in pts]
    mx = sum(xs) / len(xs); my = sum(ys) / len(ys)
    den = sum((x - mx) ** 2 for x in xs) or 1
    b = max(0.0, sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / den); a = my - b * mx
    return lambda n: math.exp(a + b * n)

def terms_needed(pieces_failed, max_shift=4, hold=2):
    """Cost theorem (explicit model): if every relation with at most `pieces_failed` pieces is certified not to fit,
    any relation that fits needs at least pieces_failed + 1 pieces; the verb relations need at least (pieces) visible
    equations, each using up to max_shift earlier terms, plus `hold` held-out terms. So at least
    (pieces_failed + 1) + max_shift + hold terms are needed, and without a certificate at least 1 + 1 + hold + 3."""
    if pieces_failed is None: return 7
    return pieces_failed + 1 + max_shift + hold

def time_to_terms(have, need, next_size, predictor, cap=1e9):
    """Predicted seconds to obtain need - have more small cases, starting at next_size (sum of predicted costs)."""
    if have >= need: return 0.0
    if predictor is None: return None
    tot = 0.0
    for i in range(need - have):
        tot += predictor(next_size + i)
        if tot > cap: return math.inf
    return tot

# ---------------------------------------------------------------- the allocation problem, solved by the engine itself
_PLAN_TEMPLATE = '''# the engine's own time-allocation problem (written by the scheduler; solved by the engine's evaluator)
PARAMS = {{"K": {K}}}
_G = {G!r}
def _gain(v):
    return sum(_G[i][min(k, len(_G[i]) - 1)] for i, k in enumerate(v))
K = param("K"); v = var("v")
PROBLEM = maximum(v, tuples({doms}), opaque(_gain, v), {sumterm} <= K)
'''

def _solve_plan(K, G, workdir):
    """Write the allocation problem as a term and solve it with the engine's own evaluator (exhaustively)."""
    from .spec import Spec
    m = len(G)
    path = os.path.join(workdir, f'plan_{os.getpid()}.py')
    doms = ', '.join(['integers(0, K)'] * m)
    sumterm = ' + '.join(f'v[{i}]' for i in range(m)) if m else '0'
    open(path, 'w').write(_PLAN_TEMPLATE.format(K=K, G=[list(g) for g in G], doms=doms, sumterm=sumterm))
    spec = Spec(path); P = spec.params; best = None; arg = None
    for x in spec.space(P):
        if spec.holds(x, P):
            val = spec.val(x, P)
            if best is None or val > best or (val == best and sum(x) < sum(arg)): best, arg = val, x
    return arg, best

def _planner_child(conn, workdir):
    while True:
        try: msg = conn.recv()
        except EOFError: return
        if msg is None: return
        t = time.time()
        try:
            arg, best = _solve_plan(msg['K'], msg['G'], workdir)
            conn.send(dict(alloc=list(arg) if arg else None, value=best, seconds=time.time() - t, gen=msg['gen']))
        except Exception as e:
            conn.send(dict(alloc=None, error=repr(e)[:200], seconds=time.time() - t, gen=msg['gen']))

class Planner:
    """A separate process that solves allocation problems; the parent never waits for it."""
    def __init__(self, workdir):
        self.ok = True
        try:
            ctx = mp.get_context('spawn'); a, b = ctx.Pipe()
            self.p = ctx.Process(target=_planner_child, args=(b, workdir), daemon=True); self.p.start(); self.conn = a
        except Exception:
            self.ok = False
        self.gen = 0; self.latest = None; self.cpu = 0.0; self.pending = False
    def ask(self, K, G):
        if not self.ok or self.pending: return
        self.gen += 1; self.conn.send(dict(K=K, G=G, gen=self.gen)); self.pending = True
    def poll(self):
        if not self.ok: return self.latest
        try:
            while self.conn.poll():
                r = self.conn.recv(); self.pending = False; self.cpu += r.get('seconds', 0)
                if r.get('alloc') is not None: self.latest = r
        except Exception: self.ok = False
        return self.latest
    def close(self):
        try: self.conn.send(None); self.p.join(1)
        except Exception: pass
        try: self.p.kill()
        except Exception: pass

# ---------------------------------------------------------------- V94 rule (the fallback)
def v94_choice(stats, rng, active):
    """stats[op] = dict(gain=..., seconds=..., tries=...). Normalised gain rates, a small exploration bonus, and a 3%
    chance for operations with 3+ tries and no gain (never switched off)."""
    rates = {op: stats[op]['gain'] / max(1e-3, stats[op]['seconds']) for op in active}
    top = max(rates.values()) if rates else 0
    n = sum(stats[op]['tries'] for op in active) + 1
    score = {}
    for op in active:
        st = stats[op]
        if st['tries'] >= 3 and st['gain'] == 0: score[op] = None; continue
        score[op] = (rates[op] / top if top > 0 else 0) + 0.15 * math.sqrt(math.log(n + 1) / (st['tries'] + 1))
    live = [op for op in active if score[op] is not None]
    if not live or rng.random() < 0.03 * len([o for o in active if score[o] is None]):
        return rng.choice(active)
    return max(live, key=lambda o: score[o])

def gain_table(K, slice_s, potential, current, p_pay, t_pay, step=False):
    """Expected evidence gain after k slices (k = 0..K): a ramp to p_pay * (potential - current) over t_pay seconds,
    or a step at t_pay (operations that pay nothing until a threshold, such as enough small cases)."""
    lift = max(0, potential - current) * p_pay
    out = []
    for k in range(K + 1):
        t = k * slice_s
        if t_pay is None or t_pay == math.inf: out.append(0.0)
        elif step: out.append(lift if t >= t_pay else 0.0)
        else: out.append(lift * min(1.0, t / max(t_pay, 1e-3)))
    return [round(x, 4) for x in out]
