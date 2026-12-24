"""The genesis loop: pose subquestions, solve them by search, name what works, and learn the search order.

Each round, every open subquestion (qgraph.subquestions, smallest first) is searched with the current order and
library (fast.synthesise; every answer is checked by the reference interpreter on judge-labelled examples it was not
searched on). A solved one becomes a named library operation whose body is the program found; later searches may
call it at the cost the order gives it.

The order (docs/BASELINE.md, B6) starts uniform: every operation costs 1. After a round, the engine proposes a new
order from its own solutions: an operation's cost is 1 plus how many halvings its frequency in solutions lies below
the most frequent one's (at most 3 more), so moves that keep helping become cheap and moves that never help dear. A
proposed order is adopted only if, on the validation subquestions, it solves at least as many and searches less in
total than the current one (B9's rule, with rollback: the current order is kept otherwise). Library operations are
counted like the others.

Everything is recorded: every search, its cost, the examples the judge labelled, orders proposed and their verdicts.
"""
from collections import Counter
import copy
import math
import random
import time

from . import b3, fast, qgraph, search

SEED_ORDER = dict(search.ORDER)


def uses(prog, out):
    h = prog[0]
    if h in ('in', 'x', 'acc', 'k'):
        return
    if h == 'call':
        out[('call', prog[1])] += 1
        for a in prog[2:]:
            uses(a, out)
        return
    out[h] += 1
    for a in prog[1:]:
        uses(a, out)


def result_kind(m):
    """Whether a move returns a single value (a number, a boolean, or whatever its argument is) or a structure
    (a tuple), by B3's signatures; library operations return single values here."""
    if type(m) is tuple:
        return 'scalar'
    return 'structure' if b3.OPS[m][2] == 'T' else 'scalar'


def propose_order(solutions, lib):
    """The seed rule for a new order, from the engine's own solutions: a move that some solution used costs 1; a
    move never used costs 2 if it returns a single value and 3 if it builds a structure no solution has needed (2
    once one has). The rule is a seed: the order it makes is adopted only on evidence (Genesis.adapt), and the rule
    itself is replaceable."""
    c = Counter()
    for prog in solutions:
        seen = Counter()
        uses(prog, seen)
        for m in seen:
            c[m] += 1                              # in how many solutions a move appears
    moves = list(SEED_ORDER)+[('call', n) for n in lib]
    if not any(c[m] for m in moves):
        return dict(SEED_ORDER, **{('call', n): 1 for n in lib})
    structures_used = any(c[m] for m in moves if result_kind(m) == 'structure')
    out = {}
    for m in moves:
        if c[m]:
            out[m] = 1
        else:
            out[m] = 3 if result_kind(m) == 'structure' and not structures_used else 2
    return out


class Judge:
    """Labels examples with the problem's own evaluator; counts every question."""

    def __init__(self, evaluate):
        self.evaluate = evaluate
        self.questions = 0

    def __call__(self, m, params, cap):
        self.questions += 1
        return self.evaluate(m, params, cap)


class Genesis:
    def __init__(self, evaluate, seed=0, max_cost=9, budget=1_500_000, n_examples=6, n_pool=24, library_size=16,
                 learn_order=True, use_library=True, log=None):
        self.judge = Judge(evaluate)
        self.rng = random.Random(seed)
        self.max_cost, self.budget = max_cost, budget
        self.n_examples, self.n_pool = n_examples, n_pool
        self.library_size = library_size
        self.learn_order, self.use_library = learn_order, use_library
        self.order = dict(SEED_ORDER)
        self.lib = {}                     # name -> (arity, body)
        self.solutions = {}               # subquestion text -> program
        self.cache = {}
        self.records = []
        self.orders = []
        self.tried = 0
        self.log = log or (lambda s: None)

    def data(self, q):
        if q['text'] not in self.cache:
            # The search's examples are small, so its trial runs are cheap; the check uses larger ones as well.
            ex = qgraph.examples(q, self.rng, self.judge, self.n_examples, small=12)
            pool = qgraph.examples(q, self.rng, self.judge, self.n_pool)
            self.cache[q['text']] = (ex, pool)
        return self.cache[q['text']]

    def attempt(self, q, order=None, lib=None, budget=None):
        ex, pool = self.data(q)
        if len(ex) < self.n_examples or len(pool) < self.n_pool//2:
            return dict(program=None, tried=0, reason='too few judged examples')
        t0 = time.time()
        r = fast.synthesise(ex, pool, lib if lib is not None else self.lib, order or self.order, self.max_cost,
                            budget or self.budget)
        r['seconds'] = round(time.time()-t0, 1)
        return r

    def name(self, q, prog):
        """A solved subquestion's program becomes a library operation, if it is not trivial."""
        if not self.use_library or b3.size_of(prog) < 4 or prog[0] == 'call':
            return None
        name = f'q{len(self.lib)}'
        self.lib[name] = (q['vars'], prog)
        self.order[('call', name)] = 1
        if len(self.lib) > self.library_size:
            used = Counter()
            for p in self.solutions.values():
                uses(p, used)
            drop = min((n for n in self.lib if n != name), key=lambda n: used[('call', n)])
            self.lib.pop(drop)
            self.order.pop(('call', drop), None)
        return name

    def round(self, tasks):
        solved = 0
        for q in tasks:
            if q['text'] in self.solutions:
                continue
            r = self.attempt(q)
            self.tried += r.get('tried', 0)
            rec = dict(text=q['text'], solved=r['program'] is not None, tried=r.get('tried', 0),
                       seconds=r.get('seconds'), program=b3.show(r['program']) if r['program'] else None)
            if r['program'] is not None:
                self.solutions[q['text']] = r['program']
                rec['named'] = self.name(q, r['program'])
                solved += 1
            self.records.append(rec)
            self.log(f"{'solved' if rec['solved'] else 'open  '} {q['text'][:60]:60s} {rec['program'] or ''} "
                     f"tried {rec['tried']}")
        return solved

    def score(self, tasks, order, budget):
        """(solved, total tried) on tasks with this order and the current library; nothing is learned."""
        s, t = 0, 0
        for q in tasks:
            r = self.attempt(q, order, budget=budget)
            s += r['program'] is not None
            t += r.get('tried', 0) if r['program'] is not None else budget
        return s, t

    def adapt(self, valid, budget):
        """Propose an order from the solutions so far; adopt it only if the validation tasks do better."""
        if not self.learn_order:
            return False
        cand = propose_order(list(self.solutions.values()), self.lib)
        if cand == self.order:
            return False
        cur = self.score(valid, self.order, budget)
        new = self.score(valid, cand, budget)
        self.tried += cur[1]+new[1]
        keep = new[0] > cur[0] or (new[0] == cur[0] and new[1] < cur[1])
        self.orders.append(dict(proposed={str(k): v for k, v in cand.items()}, current=cur, candidate=new,
                                adopted=keep))
        self.log(f'order proposed: validation {new} against {cur}: {"adopted" if keep else "kept the old one"}')
        if keep:
            self.order = cand
        return keep


# ---------------------------------------------------------------- an order judged by the search it implies

LOOP_WEIGHT = 16       # trying a program with a loop or a higher-order operation costs about this many plain ones


def counts(order, lib_arity, leaves, max_cost):
    """The work of trying every program of each cost under an order (no pruning): plain programs count 1, programs
    with a higher-order operation LOOP_WEIGHT. Leaves cost 1; an operation adds its cost to its arguments'."""
    plain, total = [0]*(max_cost+1), [0]*(max_cost+1)
    plain[1] = total[1] = leaves
    arity = {m: len(b3.OPS[m][1]) for m in order if type(m) is not tuple}
    arity.update({m: lib_arity[m[1]] for m in order if type(m) is tuple and m[1] in lib_arity})
    for c in range(2, max_cost+1):
        tp = tt = 0
        for m, k in arity.items():
            rest = c-order[m]
            if rest < k:
                continue
            higher = type(m) is not tuple and m in b3.HIGHER
            for split in search.compositions(rest, k):
                a = b = 1
                for part in split:
                    a *= plain[part]
                    b *= total[part]
                tt += b
                tp += 0 if higher else a
        plain[c], total[c] = tp, tt
    return [p+LOOP_WEIGHT*(t-p) for p, t in zip(plain, total)]


def cost_under(prog, order):
    h = prog[0]
    if h in ('in', 'x', 'acc', 'k'):
        return 1
    if h == 'call':
        return order.get(('call', prog[1]), 2)+sum(cost_under(a, order) for a in prog[2:])
    return order[h]+sum(cost_under(a, order) for a in prog[1:])


def effort(order, solutions, lib, leaves=8, max_cost=14):
    """The search the order implies for the programs it has needed: the sum over solutions of log2 of the number of
    programs no dearer than the solution. Lower is better."""
    n = counts(order, {k: a for k, (a, _) in lib.items()}, leaves, max_cost)
    cum = [0]*(max_cost+1)
    for c in range(1, max_cost+1):
        cum[c] = cum[c-1]+n[c]
    total = 0.0
    for prog in solutions:
        c = min(cost_under(prog, order), max_cost)
        total += math.log2(max(1, cum[c]))
    return total


def optimise_order(solutions, lib, start=None, choices=(1, 2, 3)):
    """Coordinate descent on the costs of the moves the solutions used, from the seed rule's order, minimising the
    implied search (effort). Moves never used keep the seed rule's exploratory costs."""
    order = dict(start or propose_order(solutions, lib))
    used = Counter()
    for p in solutions:
        uses(p, used)
    best = effort(order, solutions, lib)
    improved = True
    while improved:
        improved = False
        for m in [m for m in order if used[m]]:
            for c in choices:
                if c == order[m]:
                    continue
                trial = dict(order, **{m: c})
                e = effort(trial, solutions, lib)
                if e < best-1e-9:
                    order, best, improved = trial, e, True
    return order
