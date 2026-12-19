"""CP80 numerical experiments: discriminate witness programs by intervention.
Programs see literal occurrences, never target values or task labels. Every
accepted outcome is an explicit existential proof replayed on that task.
"""
from . import proof_rules as Q, scoped_proof as C, elementary as E
from . import universal_discovery as U, base_objects as O
from .program_kernel import Invalid
from .b_composition import compose, dependencies


def layout(a, m, t):
    """Expose literal positions separately even if the B DAG shares a value."""
    g, c = C.goal_context(a, t)
    if c is not C.empty(a) or g.op != 'term/exists' or g.args[2].op == 'term/exists':
        raise Invalid('not an unscoped scalar goal')
    paths, values = [], []
    def walk(x, path):
        m.pay('iv_layout')
        if x.op == 'term/const':
            value = Q.literal(a, x)
            if E.sort(value) != 'N':
                raise Invalid('not numeric')
            paths.append(path)
            values.append(value)
            return ('slot',)
        if x.op == 'term/var':
            return ('var',)
        if x.op is None or x.op[5:] not in E.SIGNATURES:
            raise Invalid('outside scalar primitives')
        return (x.op, *(walk(y, path+(i,)) for i, y in enumerate(x.args)))
    shape = walk(g.args[2], (2,))
    if not values:
        raise Invalid('no ports')
    return shape, tuple(paths), tuple(values)


def prove(a, m, t, v):
    m.pay('iv_trial')
    if not E.integer_literal(v):
        raise Invalid('witness type')
    U.trial_body(a, m, t, v)
    return U.witness_proof(a, m, t, v)


def change(a, m, t, paths, values, i, j):
    """One observable coordinate changes. No solving or labeling here."""
    m.pay('iv_mutate', 1 + len(paths[i]))
    v = U.step(m, 'add', (values[i], values[j]))
    new = Q.replace_at(a, t.args[0], paths[i], Q.const(a, v))
    return C.task(a, new)


def vectors(m, rows):
    """Typed arithmetic closure. Merge programs only if all samples agree."""
    seen, reg = set(), []
    for i, column in enumerate(zip(*rows)):
        m.pay('iv_column', len(rows))
        if column not in seen:
            seen.add(column)
            reg.append((column, U.arg(i)))
            yield reg[-1]
    i = 0
    while i < len(reg):
        for j, k in U.frontier_tuples(i, 2):
            for op, sig in E.SIGNATURES.items():
                m.pay('iv_expand')
                if sig != ('NN', 'N'):
                    continue
                left, right = reg[j], reg[k]
                try:
                    col = tuple(U.step(m, op, pair) for pair in zip(left[0], right[0]))
                except Invalid:
                    continue
                if col not in seen:
                    seen.add(col)
                    reg.append((col, U.app(op, left[1], right[1])))
                    yield reg[-1]
        i += 1


class Interventions:
    def __init__(self, a, m):
        self.a, self.m = a, m
        self.models, self.events = {}, []

    def snapshot(self):
        return self.a.pack(self.a.seq(*(self.a.call('research/witness',
                           self.a.datum(k), self.a.datum(p)) for k, p in self.models.items())))

    def restore(self, wire):
        for d in self.a.unpack(wire).args:
            k, p = O.need(d, 'research/witness', 2)
            self.models[self.a.value(k)] = self.a.value(p)

    def solve(self, t, use=True, transfer=True):
        a, m = self.a, self.m
        shape, paths, values = layout(a, m, t)
        m.pay('iv_lookup')
        if use and shape in self.models:
            p = self.models[shape]
            try:
                v = U.run_program(m, p, values, {})
                return prove(a, m, t, v), p, 'witness-reuse', ()
            except Invalid:
                pass
        if use and transfer:
            for p, trace in compose(m, shape, self.models):
                try:
                    v = U.run_program(m, p, values, {})
                    return prove(a, m, t, v), p, 'composed', trace
                except Invalid:
                    continue
        # Identical cold search for all numeric controls. This synthesizes
        # expressions from the statement, without iterating the integer domain.
        for v, p in U.Synthesis(m, U.Book(), values, False).candidates():
            if p is not None:
                try:
                    return prove(a, m, t, v), p, 'scalar-search', ()
                except Invalid:
                    pass
        raise Invalid('no scalar candidate')

    def learn(self, t, proof, program, active, adaptive=True):
        a, m = self.a, self.m
        shape, paths, values = layout(a, m, t)
        C.replay(a, m, t, proof)
        v = U.run_program(m, program, values, {})
        if prove(a, m, t, v) is not proof:
            raise Invalid('demonstration mismatch')
        self.models[shape] = program
        if not active:
            return
        self.investigate(t, shape, paths, values, program, v, adaptive)

    def investigate(self, t, shape, paths, values, program, v, adaptive):
        a, m = self.a, self.m
        # Objective: distinguish predictions on unseen combinations. Treat a
        # counterexample as evidence only after proving the alternative.
        worlds, rows, edits = [t], [values], [None]
        for i in range(len(paths)):
            for j in range(len(paths)):
                h = change(a, m, t, paths, values, i, j)
                m.pay('iv_dedup', len(worlds))
                if h not in worlds:
                    worlds.append(h)
                    rows.append(layout(a, m, h)[2])
                    edits.append((i, j))
        known = {0: v}
        def predict(row):
            try:
                return U.run_program(m, program, row, {})
            except Invalid:
                return None
        incumbent = tuple(map(predict, rows))
        attempted = set()
        for col, candidate in vectors(m, rows):
            m.pay('iv_filter', len(known))
            if any(col[i] != y for i, y in known.items()):
                continue
            options = []
            for i in range(1, len(rows)):
                m.pay('iv_compare')
                if i not in known and col[i] != incumbent[i]:
                    options.append(i)
            if adaptive:
                # Cheapest discriminations first. Nonintegral predictions
                # cannot be certified as integer witnesses.
                m.pay('iv_order', len(options) * len(options).bit_length())
                used = dependencies(m, self.models[shape])
                options.sort(key=lambda i: (edits[i][0] in used,
                              E.integer_literal(col[i]) == E.integer_literal(incumbent[i])))
            for i in options:
                m.pay('iv_select')
                if (i, col[i]) in attempted:
                    continue
                predictions = (incumbent[i], col[i])
                event = dict(parent=a.pack(t), task=a.pack(worlds[i]), edit=edits[i],
                             incumbent=self.models[shape], challenger=candidate, status='miss')
                self.events.append(event)

                for choice, y in enumerate(predictions):
                    if y is None or (i, y) in attempted:
                        continue
                    attempted.add((i, y))
                    try:
                        p = prove(a, m, worlds[i], y)
                    except Invalid:
                        continue
                    wire = a.pack(p)
                    known[i] = y
                    event.update(status='proved', proof=wire, choice=choice)
                    if choice:
                        self.models[shape], incumbent = candidate, col
                    # Stop spending once a discriminating experiment has
                    # confirmed a program using the whole exposed interface.
                    if dependencies(m, self.models[shape]) == set(range(len(values))):
                        return
                    break
                if candidate == self.models[shape] or (i in known and col[i] != known[i]):
                    break
            if len(known) == len(rows):
                break
