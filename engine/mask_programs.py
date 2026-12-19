"""Synthesize operations on finite sets, with exact local rechecking.

One bit denotes one possible assignment. The task supplies a predicate over
comparisons. Its counterexamples are a Boolean function of their truth
values. Search a circuit for that function, independent of the comparisons.
A previous circuit can be called on NEW argument circuits. Persist expanded
B expressions, so no executable host code or external references are needed.
"""
from itertools import permutations, product
from pathlib import Path
import json
import os
import tempfile

from invention import digest, need
from psolve import base_objects as O
from psolve.universal_discovery import Exhausted

FORMAT = 'psolve/masks-1'
ARITY = {'not': 1, 'and': 2, 'or': 2}
MAX_INPUTS = 4
MAX_SIZE = 127


def memory(path=None):
    if path is None or not path.exists():
        return {'format': FORMAT, 'operations': []}
    if path.stat().st_size > 1_000_000:
        raise ValueError('mask memory too large')
    return validate_memory(json.loads(path.read_text()))


def validate_memory(data):
    if not isinstance(data, dict) or data.get('format') != FORMAT or not isinstance(data.get('operations'), list):
        raise ValueError('expected a mask memory')
    if 'mode' in data or len(data['operations']) > 64:
        raise ValueError('unsupported memory settings')
    for record in data['operations']:
        if not isinstance(record, dict) or not {'id', 'program', 'table', 'inputs'} <= record.keys():
            raise ValueError('invalid mask record')
        if not isinstance(record['id'], str) or digest(record['program']) != record['id']:
            raise ValueError('invalid program digest')
    stored = data.get('partitions', [])
    if (not isinstance(stored, list) or len(stored) > 64 or
            any(not isinstance(r, dict) or r.get('goal') != 'weighted coordinate partitions'
                or not isinstance(r.get('id'), str) or not isinstance(r.get('coefficients'), list)
                for r in stored)):
        raise ValueError('invalid partition recipes')
    return data


def learn(book, report):
    """Use only locally verified operations from completed, ungraded computations."""
    known = {r['id'] for r in book['operations']}
    for route in report['routes']:
        if route['name'] != 'invention' or route['status'] != 'candidate':
            continue
        ev = route['evidence']
        if 'quotients' in ev['details']:
            # Rebuild these coefficients against local partitions before
            # use. Neither the subproblem counts nor any grade are stored.
            recipes = book.setdefault('partitions', [])
            for op in ev['operations']:
                if (op.get('goal') == 'weighted coordinate partitions' and op.get('accepted')
                        and len(recipes) < 64 and all(row['id'] != op['id'] for row in recipes)):
                    recipes.append(dict(goal=op['goal'], id=op['id'], source=report['task_digest'],
                                        coefficients=op['coefficients']))
        if 'mask_plan' not in ev['details']:
            continue
        for record in ev['operations']:
            if record.get('goal') != 'forbidden mask' or not record.get('synthesized') or not record.get('accepted'):
                continue
            if record['id'] in known or len(known) >= 64:
                continue
            book['operations'].append(dict(id=record['id'], program=record['program'],
                inputs=record['inputs'], table=record['table'], parents=record['parents'],
                source=report['task_digest'], cost=record['work']))
            known.add(record['id'])


def save(path, book):
    """Atomic replacement for a single writer."""
    with tempfile.NamedTemporaryFile(dir=path.parent, mode='w', delete=False) as f:
        tmp = Path(f.name)
        json.dump(book, f, sort_keys=True, separators=(',', ':'))
        f.write('\n')
    try:
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def columns(n):
    return [sum(1 << row for row in range(1 << n) if row & (1 << j)) for j in range(n)]


def gate(op, operands, full):
    if op == 'not':
        return full ^ operands[0]
    if op == 'and':
        return operands[0] & operands[1]
    if op == 'or':
        return operands[0] | operands[1]
    raise ValueError('unknown mask instruction')


def interpret(tree, values, full, meter, words=1):
    cache = {}

    def visit(t):
        if t.op == 'term/var':
            return values[t.args[0].atom]
        if t not in cache:
            meter.pay('mask_gate', words)
            cache[t] = gate(t.op[5:], [visit(c) for c in t.args], full)
        return cache[t]

    return visit(tree)


def imports(lab, book):
    """The only legal imported syntax is a bounded Boolean tree over input ports."""
    need(len(book['operations']) <= 64, 'too many stored operations')
    for row in book['operations']:
        n = row['inputs']
        need(type(n) is int and 1 <= n <= MAX_INPUTS, 'invalid arity')
        wire = row['program']
        need(isinstance(wire, dict) and isinstance(wire.get('nodes'), list), 'invalid B data')
        need(0 < len(wire['nodes']) <= 256 and digest(wire) == row['id'], 'invalid program digest')
        need(all(isinstance(node, list) and len(node) == 3 and node[0] in ('apply','symbol','atom')
                 and isinstance(node[1], list) and node[1] and node[1][0] in ('str','none')
                 and isinstance(node[2], list) and len(node[2]) <= 3 for node in wire['nodes']),
             'unexpected wire format')
        tree = lab.a.unpack(wire)
        values = dict(zip('abcd', columns(n)))
        size = 0

        def check(t):
            nonlocal size
            size += 1
            need(size <= MAX_SIZE, 'oversized circuit')
            if t.op == 'term/var':
                need(t in [lab.var(s) for s in values], 'invalid input')
                return
            need(t.op in ('term/not', 'term/and', 'term/or') and
                 len(t.args) == ARITY[t.op[5:]], 'invalid gate')
            for child in t.args:
                check(child)

        check(tree)
        actual = interpret(tree, values, (1 << (1 << n)) - 1, lab.m)
        need(actual == row['table'], 'incorrect stored truth table')
        if size > 3:
            yield row['id'], n, tree


def boolean_target(lab, condition):
    """Abstract each distinct atomic comparison as an independent input."""
    atoms = []

    def abstract(t):
        lab.m.pay('abstract')
        op = t.op[5:]
        if op in ARITY:
            return lab.t(op, *(abstract(c) for c in t.args))
        need(op in ('lt', 'le', 'ne', 'eq'), 'requires atomic comparisons')
        if t not in atoms:
            atoms.append(t)
        need(len(atoms) <= MAX_INPUTS, 'too many independent predicates')
        return lab.var('abcd'[atoms.index(t)])

    body = abstract(condition)
    names = 'abcd'[:len(atoms)]
    table = 0
    # Scalar evaluator is separate from the packed circuit interpreter.
    for row in range(1 << len(atoms)):
        env = {name: bool(row & (1 << j)) for j, name in enumerate(names)}
        if not lab.apply(body, **env):
            table |= 1 << row
    return atoms, table, lab.t('not', body)


def synthesize(lab, condition, book):
    atoms, target, literal = boolean_target(lab, condition)
    n = len(atoms)
    full = (1 << (1 << n)) - 1
    start = lab.m.paid
    event = dict(goal='forbidden mask', inputs=n, table=target, tested=0,
                 accepted=False, rejected=[], atoms=[O.show(t) for t in atoms])
    lab.events.append(event)
    mode = book.get('mode', 'adaptive')
    need(mode in ('adaptive', 'literal', 'search'), 'invalid mask strategy')
    event['mode'] = mode
    names = 'abcd'[:n]

    def nodes(t, seen):
        if t in seen or t.op == 'term/var':
            return 0
        seen.add(t)
        return 1 + sum(nodes(c, seen) for c in t.args)

    original = nodes(literal, set())
    event['literal_gates'] = original
    tree, deps, size, level = literal, set(), None, None
    if mode != 'literal':
        # Reserve execution work in the normal solver. A search-only arm
        # separately measures synthesis failures without this fallback.
        old_cap = lab.m.cap
        if mode == 'adaptive':
            lab.m.cap = min(old_cap, lab.m.paid + (old_cap-lab.m.paid)//6)
        try:
            tree, deps, size, level = search(lab, book, event, target, names, full)
            if mode == 'adaptive' and nodes(tree, set()) > original:
                event['fallback'] = 'larger than direct execution'
                tree, deps, size, level = literal, set(), None, None
        except Exhausted:
            if mode != 'adaptive':
                raise
            event['fallback'] = 'search allowance exhausted'
        finally:
            lab.m.cap = old_cap
    event.update(synthesized=level is not None, gates=nodes(tree, set()))
    # Check the expanded B program, including all imported substitutions.
    need(interpret(tree, dict(zip(names, columns(n))), full, lab.m) == target,
         'failed expanded circuit replay')
    packed = lab.a.pack(tree)
    key = digest(packed)
    event.update(accepted=True, expression=O.show(tree), id=key, program=packed,
                 parents=sorted(deps - {key}), reused=bool(deps), level=level,
                 expanded=size, work=lab.m.paid-start,
                 proof='All Boolean assignments checked against the scalar predicate.')
    need(not lab.ablate, 'withheld verified mask')
    return atoms, tree


def relevant(lab, event, target, n, macros):
    """Try a learned function as a summary of a subset of inputs.

    Require a lossless substitution somewhere before expanding a macro in
    unrestricted search. Failure excludes this kind of substitution only.
    A circuit with overlapping inputs might still have used the macro.
    """
    cols = columns(n)
    full = (1 << (1 << n)) - 1
    event['screen'] = []
    for key, k, tree in macros:
        trial = dict(id=key, eligible=False, checked=0)
        event['screen'].append(trial)
        # For a fixed subset, input permutations with identical output
        # partitions need only one test. Complementary bits partition alike.
        seen = set()
        for indices in permutations(range(n), k):
            values = dict(zip('abcd', (cols[i] for i in indices)))
            col = interpret(tree, values, full, lab.m)
            others = ((1 << n) - 1) ^ sum(1 << i for i in indices)
            signature = (others, min(col, full ^ col))
            if signature in seen:
                continue
            seen.add(signature)
            trial['checked'] += 1
            classes = {}
            for row in range(1 << n):
                lab.m.pay('summary_test')
                summary = (row & others, col >> row & 1)
                earlier = classes.setdefault(summary, row)
                if (target >> row ^ target >> earlier) & 1:
                    trial.setdefault('first_collision', dict(ports=list(indices), rows=[earlier, row]))
                    break
            else:
                trial.update(eligible=True, ports=list(indices))
                yield key, k, tree
                break


def search(lab, book, event, target, names, full):
    n = len(names)
    macros = list(imports(lab, book))
    if event['mode'] == 'adaptive' and macros:
        macros = list(relevant(lab, event, target, n, macros))
    # One representative per full truth table. A learned gate has one
    # search step. Execution still pays for every expanded primitive.
    seen, layers = {}, [[]]
    for s, col in zip(names, columns(n)):
        seen[col] = (lab.var(s), frozenset(), 1)
        layers[0].append(col)

    def substitute(t, args):
        if t.op == 'term/var':
            return args['abcd'.index(t.args[0].atom)]
        return lab.t(t.op[5:], *(substitute(c, args) for c in t.args))

    def compositions(total, k):
        if k == 1:
            yield (total,)
        else:
            for i in range(total+1):
                for rest in compositions(total-i, k-1):
                    yield (i,) + rest

    ops = macros + [(op, k, None) for op, k in ARITY.items()]
    level = 0
    while target not in seen:
        level += 1
        layers.append([])
        for op, k, macro in ops:
            for sizes in compositions(level-1, k):
                lab.m.pay('mask_layer')
                if any(not layers[i] for i in sizes):
                    continue
                for inputs in product(*(layers[i] for i in sizes)):
                    lab.m.pay('mask_candidate')
                    if op in ('and', 'or') and inputs[0] > inputs[1]:
                        continue
                    event['tested'] += 1
                    if macro is None:
                        result = gate(op, inputs, full)
                    else:
                        result = interpret(macro, dict(zip('abcd', inputs)), full, lab.m)
                    if result in seen:
                        continue
                    args, parents, costs = zip(*(seen[t] for t in inputs))
                    deps = frozenset().union(*parents)
                    size = 1 + sum(costs)
                    if macro is None:
                        tree = lab.t(op, *args)
                    else:
                        # Keep an expanded size limit even for shared DAGs.
                        def expanded(t):
                            if t.op == 'term/var':
                                return costs['abcd'.index(t.args[0].atom)]
                            return 1 + sum(expanded(c) for c in t.args)
                        size = expanded(macro)
                        if size > MAX_SIZE:
                            continue
                        deps |= {op}
                        tree = substitute(macro, args)
                    if size > MAX_SIZE:
                        continue
                    seen[result] = (tree, deps, size)
                    layers[level].append(result)
                    if result == target:
                        break
                    if len(event['rejected']) < 4:
                        bit = ((result ^ target) & -(result ^ target)).bit_length()-1
                        event['rejected'].append(dict(expression=O.show(tree), row=bit,
                                                      expected=target >> bit & 1))
                if target in seen:
                    break
            if target in seen:
                break
        need(level < MAX_SIZE or target in seen, 'no new truth functions within the search limits')

    tree, deps, size = seen[target]
    return tree, deps, size, level


def apply(lab, tree, masks, full):
    return interpret(tree, dict(zip('abcd', masks)), full, lab.m, max(1, (full.bit_length()+63)//64))
