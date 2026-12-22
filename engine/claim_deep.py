"""Deeper search over split sequences, and moves invented from its proofs.

deep() tries, at each unsettled cell, every ordering, cut at 1 and stride by 2,
plus the supplied residue moves on remainders and equations, depth first to a bounded depth, until all cells below
settle. It is exhaustive within that depth, so it finds proofs that the greedy
cover misses, such as sorting three variables with nested orderings.

A proof found this way is a tree of splits. Written with axes as ranks among the
live axes of each cell's obstruction, the tree becomes a template: a composite
move that may apply to other claims. A Library keeps templates keyed by the
outline of the obstruction they solved. Later searches try a matching template's
step first at each node and fall back to the full search below it. A template
only changes the order in which splits are tried. The boundary proves every
result again from the claim, so a template cannot make a wrong claim pass.

With compose=True a stored template is also one step of the search: it is
followed from a cell, with its ranks rotated over the cell's live axes, and the
cells it leaves unsettled are searched with one less level. A proof found that
way is stored in full, so new moves can be built from earlier ones.
"""
import json
import random

from inquiry.spaces import require
from psolve.universal_discovery import Exhausted
import claims

LIMIT = 32
DEPTH = 3


def live_axes(q, sizes):
    return sorted(claims.live(q.p, sizes))


def primitives(q, cell):
    axes = live_axes(q, cell[1])
    sizes = cell[1]
    off = claims.OFF
    out = [['order', i, j] for i in axes for j in axes if i != j] if 'primitive order' not in off else []
    out += [['cut', i, 1] for i in axes if sizes[i] is None or sizes[i] > 1] if 'primitive cut' not in off else []
    out += [['stride', i, 2] for i in axes if sizes[i] is None or sizes[i] >= 2] if 'primitive stride' not in off else []
    return out


def to_roles(action, axes):
    kind, i, k = action
    if i not in axes:
        return None
    if kind == 'order':
        return ['order', axes.index(i), axes.index(k)] if k in axes else None
    return [kind, axes.index(i), k]


def from_roles(step, axes):
    kind, r, k = step
    if r >= len(axes) or kind == 'order' and k >= len(axes):
        return None
    return [kind, axes[r], axes[k] if kind == 'order' else k]


def valid(action, sizes):
    kind, i, k = action
    if not 0 <= i < len(sizes):
        return False
    n = sizes[i]
    if kind == 'cut':
        return k >= 1 and (n is None or k < n)
    if kind == 'stride':
        return 2 <= k <= 32 and (n is None or k <= n)
    return 0 <= k < len(sizes) and k != i and n != 1 and sizes[k] != 1


class Library:
    """Templates keyed by obstruction outline. scramble replaces every step at random (a control)."""
    def __init__(self, scramble=None):
        self.entries, self.scramble = [], scramble

    def matching(self, q, sizes, m):
        import claim_policy
        keys = claim_policy.outline(q, sizes, m)
        found = []
        for level, key in enumerate(keys):
            found += [e for e in self.entries if e['keys'][level] == key and e not in found]
        return found

    def add(self, q, sizes, m, template):
        import claim_policy
        self.store(claim_policy.outline(q, sizes, m), template)

    def store(self, keys, template):
        if self.scramble is not None:
            template = self.scrambled(template)
        keys = list(keys)
        for e in self.entries:
            if e['keys'] == keys and e['template'] == template:
                e['wins'] += 1
                return
        self.entries.append(dict(keys=keys, template=template, wins=1, used=0))
        while len(self.entries) > LIMIT:
            self.entries.remove(min(self.entries, key=lambda e: (e['wins'], -self.entries.index(e))))

    def scrambled(self, t):
        if t is None:
            return None
        kind = self.scramble.choice(['order', 'cut', 'stride'])
        r, k = self.scramble.randrange(3), self.scramble.randrange(3)
        step = ['order', r, (r+1+k % 2) % 3] if kind == 'order' else [kind, r, 1 if kind == 'cut' else 2]
        return [step, [self.scrambled(c) for c in t[1]]]

    def state(self):
        return json.loads(json.dumps(self.entries))


def deep(starts, neutral, predicate, m, library=None, depth=DEPTH, learn=None, compose=False):
    """Prove every start cell by bounded exhaustive search. learn collects (question, sizes, template)."""
    tree = []
    for cell in starts:
        result = claims.examine(cell, neutral, predicate, m)
        if not isinstance(result, claims.Question):
            tree.append(0)
            if result is not neutral:
                return result, tree
            continue
        guides = [e['template'] for e in library.matching(result, cell[1], m)] if library else []
        if compose:
            got = composed(cell, result, depth, guides, neutral, predicate, m, library)
            got = got and (got[0], flatten(got[1]), shape(got[1]))
        else:
            got = node(cell, result, depth, guides, neutral, predicate, m, library)
        require(got is not None, 'deep search found nothing')
        value, sub, template = got
        tree += sub
        if learn is not None and value is neutral:
            learn.append((result, cell[1], template))
        if value is not neutral:
            return value, tree
    return neutral, tree


def node(cell, q, d, guides, neutral, predicate, m, library):
    """(value, tree, template) for one unsettled cell, or None within depth d."""
    if d == 0:
        return None
    axes = live_axes(q, cell[1])
    order, seen = [], set()
    for t in guides:
        if t is not None:
            a = from_roles(t[0], axes)
            if a and valid(a, cell[1]) and json.dumps(a) not in seen:
                seen.add(json.dumps(a))
                order.append((a, t[1]))
    proposals = [(a, 'primitive '+a[0]) for a in primitives(q, cell)]
    if q.kind != 'sign':
        # Remainders and equations need the supplied residue moves.
        known = []
        for name in claims.CHOICES[q.kind]:
            if name in claims.OFF:
                continue
            a = claims.MOVES[name](q, cell, m, known)
            if a and valid(a, cell[1]):
                proposals.append((a, 'move '+name))
    source = {json.dumps(a): 'template' for a, _ in order}
    for a, name in proposals:
        if json.dumps(a) not in seen:
            seen.add(json.dumps(a))
            order.append((a, None))
            source[json.dumps(a)] = name
    for action, kids in order:
        m.pay('deep_try')
        parts = claims.children(cell, action)
        tree, templates, value = [action], [], neutral
        for k, part in enumerate(parts):
            r = claims.examine(part, neutral, predicate, m)
            if not isinstance(r, claims.Question):
                tree.append(0)
                templates.append(None)
                if r is not neutral:
                    value = r
                    break
                continue
            below = [kids[k]] if kids and k < len(kids) else []
            if library:
                below += [e['template'] for e in library.matching(r, part[1], m)]
            got = node(part, r, d-1, below, neutral, predicate, m, library)
            if got is None:
                break
            tree += got[1]
            templates.append(got[2])
            if got[0] is not neutral:
                value = got[0]
                break
        else:
            claims.fired(source[json.dumps(action)])
            return value, tree, [to_roles(action, axes), templates]
        if value is not neutral:
            claims.fired(source[json.dumps(action)])
            return value, tree, [to_roles(action, axes), templates]
    return None


def check_template(t, depth=0):
    if t is None:
        return 0
    if (type(t) is not list or len(t) != 2 or depth > 64 or type(t[1]) is not list or len(t[1]) > 32
            or type(t[0]) is not list or len(t[0]) != 3):
        raise ValueError('invalid template')
    kind, r, k = t[0]
    if kind not in ('order', 'cut', 'stride') or type(r) is not int or type(k) is not int or not 0 <= r < 4 \
            or not 0 <= k <= 32:
        raise ValueError('invalid template')
    return 1+sum(check_template(c, depth+1) for c in t[1])


def size(t):
    return 0 if t is None else 1+sum(size(c) for c in t[1])


def check(entries):
    """Validate a stored library."""
    if type(entries) is not list or len(entries) > LIMIT:
        raise ValueError('invalid library')
    for e in entries:
        if (type(e) is not dict or set(e) != {'keys', 'template', 'wins', 'used'} or type(e['keys']) is not list
                or len(e['keys']) != 4 or any(type(k) is not str for k in e['keys'])
                or any(type(e[k]) is not int or e[k] < 0 for k in ('wins', 'used'))
                or check_template(e['template']) > 4000):
            raise ValueError('invalid library')


def settings(library=None, early=False, depth=DEPTH, keep=False, compose=False):
    """Options for claims.search. keep stores templates from new proofs in the library."""
    out = dict(library=library, early=early, depth=depth, keep=keep)
    if compose:
        out['compose'] = True
    return out


# ---------------------------------------------------------------- composition
# A nested proof is [action, step in ranks, children]. A child is ('done', decisive)
# for a settled cell, ('open', cell, question, guide) for a cell still to prove,
# or a nested proof. The boundary reads cells in preorder and stops at the first
# decisive one, so anything after it is left out.

MACROS = 4


def flatten(t):
    if t[0] == 'done':
        return [0]
    out = [t[0]]
    for c in t[2]:
        out += flatten(c)
    return out


def shape(t):
    if t[0] == 'done':
        return None
    return [t[1], [shape(c) for c in t[2]]]


def follow(cell, q, template, turn, neutral, predicate, m):
    """Apply a template from a cell, with its ranks rotated by turn. Cells it does not settle become holes."""
    axes = live_axes(q, cell[1])
    turned = axes[turn % len(axes):]+axes[:turn % len(axes)] if axes else axes
    action = from_roles(template[0], turned)
    if action is None or not valid(action, cell[1]):
        return None
    m.pay('deep_macro')
    kids = []
    for k, part in enumerate(claims.children(cell, action)):
        r = claims.examine(part, neutral, predicate, m)
        if not isinstance(r, claims.Question):
            kids.append(('done', r is not neutral))
            continue
        below = template[1][k] if k < len(template[1]) else None
        sub = below and follow(part, r, below, turn, neutral, predicate, m)
        kids.append(sub or ('open', part, r, None))
    return [action, to_roles(action, axes), kids]


def composed(cell, q, d, guides, neutral, predicate, m, library):
    """(value, nested proof) for one unsettled cell, or None within d steps. A template counts as one step."""
    if d == 0:
        return None
    axes = live_axes(q, cell[1])
    candidates, seen = [], set()
    for t in guides:
        if t is not None:
            a = from_roles(t[0], axes)
            if a and valid(a, cell[1]) and json.dumps(a) not in seen:
                seen.add(json.dumps(a))
                candidates.append(('step', a, t[1]))
    if library:
        for e in library.matching(q, cell[1], m)[:MACROS]:
            for turn in range(max(1, len(axes))):
                candidates.append(('macro', e['template'], turn))
    proposals = primitives(q, cell)
    if q.kind != 'sign':
        known = []
        for name in claims.CHOICES[q.kind]:
            if name in claims.OFF:
                continue
            a = claims.MOVES[name](q, cell, m, known)
            if a and valid(a, cell[1]):
                proposals.append(a)
    for a in proposals:
        if json.dumps(a) not in seen:
            seen.add(json.dumps(a))
            candidates.append(('step', a, None))
    for kind, a, extra in candidates:
        m.pay('deep_try')
        if kind == 'macro':
            tree = follow(cell, q, a, extra, neutral, predicate, m)
            if tree is None:
                continue
        else:
            kids = []
            for k, part in enumerate(claims.children(cell, a)):
                r = claims.examine(part, neutral, predicate, m)
                if not isinstance(r, claims.Question):
                    kids.append(('done', r is not neutral))
                else:
                    kids.append(('open', part, r, extra[k] if extra and k < len(extra) else None))
            tree = [a, to_roles(a, axes), kids]
        status, tree = complete(tree, d-1, neutral, predicate, m, library)
        if status != 'fail':
            return (not neutral if status == 'decided' else neutral), tree
    return None


def complete(t, d, neutral, predicate, m, library):
    """Prove the holes of a nested proof in preorder. Return ('ok' | 'decided' | 'fail', proof)."""
    if t[0] == 'done':
        return ('decided' if t[1] else 'ok'), t
    if t[0] == 'open':
        _, part, r, guide = t
        below = [guide] if guide is not None else []
        if library:
            below += [e['template'] for e in library.matching(r, part[1], m)]
        got = composed(part, r, d, below, neutral, predicate, m, library)
        if got is None:
            return 'fail', None
        return ('decided' if got[0] is not neutral else 'ok'), got[1]
    kids = []
    for c in t[2]:
        status, sub = complete(c, d, neutral, predicate, m, library)
        if status == 'fail':
            return 'fail', None
        kids.append(sub)
        if status == 'decided':
            return 'decided', [t[0], t[1], kids]
    return 'ok', [t[0], t[1], kids]
