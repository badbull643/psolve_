"""Evaluate an encoding's answer at given parameter values, inside a separate worker process with a time cap.

The worker loads the encoding once and serves many evaluations; it is killed and restarted only after a time-out.
This works the same on Windows (no fork) and Linux. Unbounded searches stream partial results, so a time-out still
says how far the search got. Nothing here knows anything about a particular problem.
"""
import multiprocessing as mp, time, traceback

def _dovetail(spec, P, send, S):
    """V108: fair interleaving. Every outer object whose inner unbounded search is still open gets a budget of inner
    steps per round; the budget doubles each round and, for an unbounded outer domain, more objects join each round.
    Decided objects are certain; open ones are reported as open."""
    from . import unbsearch as U
    k = spec.kind; it = iter(S); items = []; status = {}      # status[i]: True / False / None (open)
    def more(m):
        for _ in range(m):
            try: items.append(next(it))
            except StopIteration: return False
        return True
    exhausted_outer = not more(4096 if S.finite else 64)
    budget = 64; last = time.time(); rnd = 0
    while True:
        rnd += 1; U.BUDGET[0] = budget
        for i, x in enumerate(items):
            if status.get(i) is not None: continue
            try: status[i] = bool(spec.holds(x, P))
            except U.NeedMore: status[i] = None
        if not exhausted_outer: exhausted_outer = not more(4096 if S.finite else 64 * rnd)
        trues = [i for i in range(len(items)) if status.get(i) is True]
        opens = [i for i in range(len(items)) if status.get(i) is None]
        notes = sorted(U.ASSUMED)
        if k == 'min' and spec.score is None and trues and not any(i < trues[0] for i in opens):
            U.BUDGET[0] = None
            send(('done', dict(value=items[trues[0]], witness=items[trues[0]], exhausted=True, assumptions=notes))); return
        if k == 'exists' and trues:
            send(('done', dict(value=True, witness=items[trues[0]], exhausted=True, assumptions=notes))); return
        if k == 'forall' and any(status.get(i) is False for i in range(len(items))):
            j = next(i for i in range(len(items)) if status.get(i) is False)
            send(('done', dict(value=False, witness=items[j], exhausted=True, assumptions=notes))); return
        if exhausted_outer and not opens:
            if k == 'count': v = len(trues)
            elif k == 'min': v = min((spec.val(items[i], P) for i in trues), default=None)
            elif k == 'max': v = max((spec.val(items[i], P) for i in trues), default=None)
            elif k == 'exists': v = False
            elif k == 'forall': v = True
            else: v = None
            send(('done', dict(value=v, exhausted=True, assumptions=notes))); return
        if time.time() - last > 0.2:
            last = time.time()
            if k == 'count': send(('partial', dict(value=len(trues), checked=len(items), open=len(opens), last=items[-1] if items else None,
                                                    last_hit=items[trues[-1]] if trues else None, exhausted=False)))
            elif k in ('min', 'max') and trues:
                vals = [spec.val(items[i], P) for i in trues]
                send(('partial', dict(value=min(vals) if k == 'min' else max(vals), open=len(opens), exhausted=False)))
        budget *= 2

def _work(spec, P, send):
    k = spec.kind
    if k in ('count', 'min', 'max', 'exists', 'forall') and getattr(spec, 'cond_term', None) is not None:
        from .unbsearch import has_unbounded_inner
        if has_unbounded_inner(spec.cond_term):
            return _dovetail(spec, P, send, spec.space(P))
    if k == 'value':
        send(('done', dict(value=spec.value(**P), exhausted=True))); return
    S = spec.space(P)
    last = time.time()
    def tick(state):
        nonlocal last
        if time.time() - last > 0.2: send(('partial', state)); last = time.time()
    if k == 'count':
        c = 0
        if not S.finite:      # infinite space: count as far as time allows and report how far the search got
            for i, x in enumerate(S):
                if spec.holds(x, P): c += 1; last_hit = x
                if i % 2048 == 0: tick(dict(value=c, checked=i + 1, last=x, last_hit=locals().get('last_hit'), exhausted=False))
            return
        for i, x in enumerate(S):
            if spec.holds(x, P): c += 1
            if i % 2048 == 0: tick(dict(count_so_far=c, checked=i + 1))
        send(('done', dict(value=c, exhausted=True))); return
    if k in ('max', 'min'):
        best = None; wit = None; sign = 1 if k == 'max' else -1
        for i, x in enumerate(S):
            if spec.holds(x, P):
                v = spec.val(x, P)
                if best is None or sign * v > sign * best:
                    best, wit = v, x
                    if not S.finite and k == 'min' and spec.score is None:   # ascending integers: the first hit is the minimum
                        send(('done', dict(value=best, witness=wit, exhausted=True))); return
            if i % 2048 == 0: tick(dict(value=best, witness=wit, checked=i + 1, exhausted=False))
        send(('done', dict(value=best, witness=wit, exhausted=True))); return
    if k == 'forall':            # a 'prove' question: search for a counterexample
        for i, x in enumerate(S):
            if not spec.holds(x, P): send(('done', dict(value=False, witness=x, exhausted=True))); return
            if i % 2048 == 0: tick(dict(value=None, checked=i + 1, last=x, exhausted=False))
        send(('done', dict(value=True, exhausted=True))); return
    if k == 'exists':
        for i, x in enumerate(S):
            if spec.holds(x, P): send(('done', dict(value=True, witness=x, exhausted=True))); return
            if i % 2048 == 0: tick(dict(value=None, checked=i + 1))
        send(('done', dict(value=False, exhausted=True))); return
    if k in ('all', 'sum'):
        found = []; last_x = None
        for i, x in enumerate(S):
            last_x = x
            if spec.holds(x, P): found.append(x if (k == 'all' or spec.score is None) else spec.val(x, P))
            if i % 2048 == 0: tick(dict(found=list(found), checked=i + 1, last=last_x, exhausted=False))
        v = sorted(found) if k == 'all' else sum(found)
        send(('done', dict(value=v, found=found, exhausted=True))); return
    raise ValueError(k)

def _serve(path, conn):
    from .spec import Spec   # importing spec also lifts the integer-printing limit in this process
    spec = Spec(path)
    while True:
        try: P = conn.recv()
        except EOFError: return
        if P is None: return
        try: _work(spec, P, conn.send)
        except Exception as e:
            conn.send(('error', dict(error=repr(e)[:300], trace=traceback.format_exc()[-800:])))

_workers = {}

class Worker:
    def __init__(self, path):
        self.path = path; self.p = None; self.conn = None
    def start(self):
        ctx = mp.get_context('spawn'); a, b = ctx.Pipe()
        self.p = ctx.Process(target=_serve, args=(self.path, b), daemon=True); self.p.start(); b.close(); self.conn = a
    def kill(self):
        if self.p is not None and self.p.is_alive(): self.p.kill()
        if self.p is not None: self.p.join(1)
        self.p = None
    def ask(self, P, cap):
        if self.p is None or not self.p.is_alive(): self.start()
        t0 = time.time(); self.conn.send(P); last = None; out = None
        while True:
            left = cap - (time.time() - t0)
            if left <= 0: break
            if self.conn.poll(min(left, 0.25)):
                try: tag, st = self.conn.recv()
                except EOFError: break
                if tag == 'partial': last = st; continue
                out = dict(status=tag, **st); break
            elif not self.p.is_alive(): break
        if out is None:
            self.kill(); out = dict(status='timeout', **(last or {}))
        out['seconds'] = round(time.time() - t0, 3)
        return out

def answer(spec, P, cap):
    """Returns dict(status='done'|'timeout'|'error', ...). On a time-out the last partial state is kept."""
    w = _workers.get(spec.path)
    if w is None: w = _workers[spec.path] = Worker(spec.path)
    out = w.ask(dict(P), cap)
    if spec.kind == 'count' and out['status'] == 'timeout' and out.get('exhausted') is False:
        out['partial_count'] = out.get('value')
    if spec.kind in ('all', 'sum') and out['status'] == 'timeout' and 'found' in out:
        f = out['found']; out['value'] = sorted(f) if spec.kind == 'all' else sum(f)
    return out

def shutdown():
    for w in _workers.values(): w.kill()
    _workers.clear()
