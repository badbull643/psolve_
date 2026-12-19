"""V2. Turn checked B subtasks into callable, transparent numerical definitions."""
from fractions import Fraction

import invention
from psolve import base_objects as B, definition_growth as D
from psolve.program_kernel import Invalid
from psolve.universal_discovery import Meter, Exhausted

GOALS = ('future lower bound', 'discrete primitive', 'run debit')
MAX_NAMES = 128
MAX_SLOTS = 48
MAX_WIDTH = 32
MAX_DEPTH = 24
MAX_COST = 20000


def initial():
    return dict(definitions={}, slots={}, recall={})


def scope(goal, width):
    return f'{goal}/{width}'


def inputs(witness):
    """Only integer leaves of the local obligation, in stable path order."""
    def visit(x):
        if type(x) is int:
            yield x
        elif type(x) is list:
            for item in x:
                yield from visit(item)
        elif type(x) is dict:
            for k in sorted(x):
                yield from visit(x[k])
    return list(visit(witness))


def selector(x):
    def index(i):
        return type(i) is int and 0 <= i < 256
    return index(x) or (type(x) is list and len(x) == 3 and x[0] in ('min', 'max')
                        and index(x[1]) and index(x[2]))


def read(x, values, meter):
    if type(x) is int:
        return values[x]
    meter.pay('name_compare', 3)
    return (min if x[0] == 'min' else max)(values[x[1]], values[x[2]])


def inspect_body(body, definitions, depth=0):
    if depth > MAX_DEPTH or type(body) is not tuple or len(body) < 2:
        raise ValueError('bad named body')
    kind, key, *xs = body
    if kind == 'arg' and type(key) is int and not xs:
        return 1
    if kind == 'const' and key == 'N' and len(xs) == 1 and type(xs[0]) is int and xs[0].bit_length() <= 256:
        return 1
    if kind == 'op' and key in D.PRIMITIVES and len(xs) == 2:
        return 1+sum(inspect_body(x, definitions, depth+1) for x in xs)
    # Definitions refer only to earlier definitions, with direct formal arguments.
    if kind == 'call' and key in definitions and all(x[0] == 'arg' for x in xs):
        return definitions[key]['size']
    raise ValueError('unregistered operation')


def register(definitions, expr, arity, meter):
    types = ['N']*arity
    name = D.name_of(types, 'N', expr)
    if name in definitions:
        return name
    if len(definitions) >= MAX_NAMES:
        raise Invalid('vocabulary full')
    size = inspect_body(expr, definitions)
    meter.pay('name_definition', 1+D.count_nodes(expr))
    if size > D.MAX_BODY or D.infer(expr, types, definitions) != 'N':
        raise Invalid('bad definition type or size')
    definitions[name] = dict(inputs=types, output='N', body=expr, size=size, order=len(definitions))
    return name


def validate(book):
    try:
        defs = {}
        if set(book) != {'definitions', 'slots', 'recall'} or len(book['slots']) > MAX_SLOTS:
            raise ValueError('invalid vocabulary')
        for name, row in sorted(book['definitions'].items(), key=lambda item: item[1]['order']):
            expr = D.decode_data(row['body'])
            n = len(row['inputs'])
            if (not 1 <= n <= MAX_WIDTH or name != register(defs, expr, n, Meter(10000))
                    or invention.canonical(defs[name]) != invention.canonical(row)):
                raise ValueError('bad definition or dependency order')
        for key, slot in book['slots'].items():
            goal, width = slot['goal'], slot['width']
            if (goal not in GOALS or type(width) is not int or not 1 <= width <= MAX_WIDTH
                    or scope(goal, width) != key):
                raise ValueError('bad subtask scope')
            if 'exact' in slot:
                if set(slot) != {'goal', 'width', 'exact'} or not isinstance(slot['exact'], str):
                    raise ValueError('bad exact fallback')
                continue
            if 'sample' in slot:
                sample = slot['sample']
                if len(sample['coefficients']) != width or invention.digest(sample['program']) != sample['operation']:
                    raise ValueError('bad practice operation')
                continue
            sources = slot['sources']
            if (len(sources) != (3 if slot['active'] else 2) or len(set(sources)) != len(sources)
                    or any(type(v) is not str or len(v) != 64 for v in sources)
                    or len(slot['evidence']) != len(sources)
                    or any(len(r) != 2 or any(type(v) is not str or len(v) != 64 for v in r)
                           for r in slot['evidence'])
                    or type(slot['active']) is not bool or type(slot['hits']) is not int or slot['hits'] < 0
                    or len(slot['args']) != len(defs[slot['name']]['inputs']) or len(slot['recipe']) != width):
                raise ValueError('bad naming evidence')
            for arg in slot['args']:
                if type(arg) is not str and not selector(arg):
                    raise ValueError('bad binding')
            for c in slot['recipe']:
                if selector(c):
                    continue
                if (type(c) is not list or len(c) != 2 or c[1] <= 0
                        or not all(type(v) is int and v.bit_length() <= 256 for v in c)):
                    raise ValueError('bad coefficient')
        for goal, r in book['recall'].items():
            if (goal not in GOALS or set(r) != {'misses', 'wait'} or
                    any(type(n) is not int or not 0 <= n <= 64 for n in r.values())):
                raise ValueError('invalid recall schedule')
    except (KeyError, TypeError, IndexError, Invalid, AttributeError) as exc:
        raise ValueError('invalid vocabulary') from exc


def describe(book):
    slots = {k: {a: b for a, b in row.items() if a != 'sample'} for k, row in book['slots'].items()}
    return dict(definitions=book['definitions'], slots=slots, recall=book['recall'],
                available=sorted(available(book)))


def available(book):
    names = set()

    def walk(expr):
        if expr[0] == 'call':
            visit(expr[1])
        elif expr[0] == 'op':
            for x in expr[2:]:
                walk(x)

    def visit(name):
        if name not in names:
            names.add(name)
            walk(book['definitions'][name]['body'])

    for row in book['slots'].values():
        if row.get('active'):
            visit(row['name'])
    return names


def compile_term(book, arena, term, meter):
    '''Resolve a local numeric B expression with nested promoted names and primitive calls.'''
    names = available(book)
    meter.pay('name_index', len(names)+1)

    def visit(node, depth):
        meter.pay('name_compile')
        if depth > MAX_DEPTH or arena.rows.get(node.ref.slot) is not node:
            raise Invalid('foreign or deep call')
        if node.op in ('term/var', 'term/const'):
            x, = B.need(node, node.op, 1)
            if x.kind != 'atom' or not (type(x.atom) is str if node.op == 'term/var' else D.typed(x.atom, 'N')):
                raise Invalid('non-numeric argument')
            return node
        args = [visit(x, depth+1) for x in node.args]
        if node.op in names:
            row = book['definitions'][node.op]
            if len(args) != len(row['inputs']):
                raise Invalid('named call arity')
            if D.expanded_size(D.expanded(D.decode_data(row['body']), book['definitions']),
                               args, meter) > D.MAX_EXPANSION:
                raise Invalid('named expansion too large')
            return expand(arena, book['definitions'], node.op, args, meter, [])
        if node.op and node.op.startswith('term/') and node.op[5:] in D.PRIMITIVES and len(args) == 2:
            return arena.call(node.op, *args)
        raise Invalid('unknown or unpromoted operation')
    return visit(term, 0)


def expand(arena, definitions, name, args, meter, calls):
    """Apply one registered name to local B terms. Never execute a stored callable."""
    row = definitions[name]
    if len(args) != len(row['inputs']):
        raise Invalid('named call arity')
    call = arena.call(name, *args)
    calls.append(name)

    def visit(expr):
        meter.pay('name_expand')
        kind, key, *children = expr
        if kind == 'call':
            return expand(arena, definitions, key, [call.args[x[1]] for x in children], meter, calls)
        if kind == 'op':
            return arena.call('term/'+key, *(visit(x) for x in children))
        return D.as_b(arena, expr, call.args)
    return visit(row['body'])


def compose(expr, definitions, meter):
    """Extract repeated single-input arithmetic, e.g. powers, across checked programs."""
    if expr[0] != 'op':
        return expr
    meter.pay('name_factor')
    left, right = [compose(x, definitions, meter) for x in expr[2:]]
    body = ('op', expr[1], left, right)
    if left[0] not in ('arg', 'call') or right[0] not in ('arg', 'call'):
        return body
    a = left if left[0] == 'arg' else left[2]
    b = right if right[0] == 'arg' else right[2]
    if a != b:
        return body

    def local(x):
        return ('arg', 0) if x[0] == 'arg' else ('call', x[1], ('arg', 0))
    name = register(definitions, ('op', expr[1], local(left), local(right)), 1, meter)
    return ('call', name, a)


def abstract(previous, current, definitions, meter, composition):
    """Align two checked terms. Varying literals must bind to observed inputs."""
    arena = B.Arena(meter)
    trees = [arena.unpack(sample['program']) for sample in (previous, current)]
    columns = list(zip(previous['inputs'], current['inputs'], strict=True))
    meter.pay('name_columns', len(columns)+1)
    bindings = []

    def column(a, b):
        meter.pay('name_bind', len(columns)+1)
        if (a, b) in columns:
            return columns.index((a, b))
        # When no single field explains both examples, try a comparison of
        # two observed fields. No goal-specific choice of field or direction.
        for i, x in enumerate(columns):
            for j, y in enumerate(columns[:i]):
                for label, op in (('min', min), ('max', max)):
                    meter.pay('name_compare', 3)
                    if (op(x[0], y[0]), op(x[1], y[1])) == (a, b):
                        return [label, j, i]
        raise Invalid('no binding for literal')

    def argument(value):
        if value not in bindings:
            bindings.append(value)
        return ('arg', bindings.index(value))

    def align(a, b):
        meter.pay('name_align')
        if a.op != b.op:
            raise Invalid('different syntax')
        if a.op == 'term/var' and a is b:
            return argument(a.args[0].atom)
        if a.op == 'term/const':
            x, y = a.args[0].atom, b.args[0].atom
            return ('const', 'N', x) if x == y else argument(column(x, y))
        if a.op not in {'term/'+k for k in D.PRIMITIVES}:
            raise Invalid('outside numerical grammar')
        return ('op', a.op[5:], *(align(x, y) for x, y in zip(a.args, b.args, strict=True)))

    body = align(*trees)
    if not 1 <= len(bindings) <= MAX_WIDTH or D.count_nodes(body) > D.MAX_BODY:
        raise Invalid('definition bounds')
    recipe = []
    for a, b in zip(previous['coefficients'], current['coefficients'], strict=True):
        if a == b:
            recipe.append(a)
        elif a[1] == b[1] == 1:
            recipe.append(column(a[0], b[0]))
        else:
            raise Invalid('unbound rational')
    if composition:
        body = compose(body, definitions, meter)
    name = register(definitions, body, len(bindings), meter)
    for source, tree in zip((previous, current), trees):
        args = arguments(arena, bindings, source['inputs'], meter)
        if expand(arena, definitions, name, args, meter, []) is not tree:
            raise Invalid('source mismatch')
    return dict(name=name, args=bindings, recipe=recipe, active=False, hits=0,
                sources=[previous['task'], current['task']],
                evidence=[[s['subtask'], s['operation']] for s in (previous, current)])


def arguments(arena, bindings, values, meter):
    return [arena.call('term/var', arena.atom(x)) if type(x) is str else
            arena.call('term/const', arena.atom(read(x, values, meter))) for x in bindings]


class Library:
    """Read-only during solving. The session learns only after a clean external pass."""
    def __init__(self, book, mode):
        self.book, self.mode = book, mode

    def learn(self, ops, task, limit):
        return observe(self.book, ops, task, self.mode, limit)

    def begin(self, lab, goal, witness):
        if goal not in GOALS:
            return
        lab.m.pay('memory_index', 3)
        audit = lab.events[-1]['library'] = dict(attempts=0, paused=False)
        if self.book['recall'].get(goal, {}).get('wait', 0):
            audit['paused'] = True
        # A subtask contains only the local proof obligation, never a grade.
        request = lab.a.call('task/subtask', lab.a.call('task/fit', lab.a.symbol(goal),
                                                        lab.a.datum(witness)))
        lab.request = request
        audit['subtask'] = invention.digest(lab.a.pack(request))

    def propose(self, lab, goal, factors):
        from invent_sum import fitted
        event = lab.events[-1]
        audit = event['library']
        key = scope(goal, len(factors))
        slot = self.book['slots'].get(key)
        lab.m.pay('name_lookup')
        if not slot or 'name' not in slot or self.mode == 'recall':
            return
        if not slot['active'] and lab.task_digest in slot['sources']:
            return
        fit, = B.need(lab.request, 'task/subtask', 1)
        target, obligation = B.need(fit, 'task/fit', 2)
        if target.atom != goal:
            raise Invalid('subtask scope mismatch')
        values = inputs(lab.a.value(obligation))
        lab.m.pay('name_inputs', 1+len(values)+len(factors))
        calls = []
        audit.update(name=slot['name'], scope=key, calls=calls, matched=False)
        try:
            args = arguments(lab.a, slot['args'], values, lab.m)
            tree = expand(lab.a, self.book['definitions'], slot['name'], args, lab.m, calls)
            coeff = [Fraction(read(x, values, lab.m)) if selector(x) else Fraction(*x) for x in slot['recipe']]
        except IndexError:
            return
        # The local verifier assumes a particular polynomial basis and degree.
        # Require exact reconstruction in that basis before running it.
        if tree is not fitted(lab, factors, coeff):
            return
        audit['matched'] = True
        yield tree
        audit['matched'] = False


def observe(book, ops, task, mode, limit):
    """All-or-nothing update. A partial comparison cannot publish a name."""
    meter = Meter(min(limit, MAX_COST))
    updated = {k: dict(v) for k, v in book.items()}
    records = []
    try:
        for op in ops:
            if 'library' not in op or 'coefficients' not in op:
                continue
            meter.pay('name_observe', 6)
            audit, goal = op['library'], op['goal']
            r = dict(updated['recall'].get(goal, dict(misses=0, wait=0)))
            if audit.get('matched'):
                key = audit['scope']
                slot = dict(updated['slots'][key])
                if slot['active']:
                    slot['hits'] += 1
                    records.append(dict(action='use', name=slot['name']))
                elif task not in slot['sources']:
                    slot.update(sources=slot['sources']+[task], active=True,
                                evidence=slot['evidence']+[[audit['subtask'], op['id']]])
                    records.append(dict(action='promote', name=slot['name'], sources=slot['sources']))
                updated['slots'][key] = slot
                continue
            if audit['paused']:
                r['wait'] = max(0, r['wait']-1)
            elif audit['attempts']:
                if op['reused']:
                    r.update(misses=0, wait=0)
                else:
                    r['misses'] = min(6, r['misses']+1)
                    r['wait'] = (1 << r['misses'])-1
            updated['recall'][goal] = r
            if mode == 'recall':
                continue
            width = len(op['coefficients'])
            values = inputs(op['witness'])
            if not 1 <= width <= MAX_WIDTH or len(values) > 256:
                continue
            key = scope(goal, width)
            if key not in updated['slots'] and len(updated['slots']) >= MAX_SLOTS:
                continue
            slot = updated['slots'].get(key, {})
            if slot.get('exact') == op['id']:
                continue
            if 'name' in slot and audit.get('scope') != key:
                continue
            if 'name' in slot:
                records.append(dict(action='withdraw', name=slot['name']))
            meter.pay('name_sample', 1+width+len(values)+len(op['program']['nodes']))
            sample = dict(task=task, inputs=values, operation=op['id'], subtask=audit['subtask'],
                          program=op['program'], coefficients=op['coefficients'])
            previous = slot.get('sample')
            if previous and previous['task'] == task:
                continue
            new = dict(goal=goal, width=width, sample=sample)
            if previous:
                defs = dict(updated['definitions'])
                try:
                    proposal = abstract(previous, sample, defs, meter, mode != 'flat')
                except (Invalid, ValueError):
                    if previous['operation'] == op['id']:
                        new = dict(goal=goal, width=width, exact=op['id'])
                    records.append(dict(action='unbound', scope=key))
                else:
                    updated['definitions'] = defs
                    new = dict(goal=goal, width=width, **proposal)
                    records.append(dict(action='nominate', name=new['name'], scope=key))
            updated['slots'][key] = new
    except Exhausted:
        return book, dict(work=meter.paid, ledger=dict(meter.count), events=[], status='budget')
    return updated, dict(work=meter.paid, ledger=dict(meter.count), events=records, status='complete')
