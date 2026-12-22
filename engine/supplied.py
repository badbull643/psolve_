"""What was supplied to the claims route, as B records the engine can read.

Every piece of the claims work that a person wrote, rather than the engine
acquiring it, is listed here with where it lives and what it does. Pieces in
the search layer have a switch: put its names in claims.OFF and the engine runs
without that piece. The ablation harness (harness/claims/ablate.py) uses the
switches to measure which pieces matter and which ones practice can stand in for.

Layers:
  search     heuristics the engine uses to find a certificate; safe to remove
  checker    the boundary's own arguments; trusted, never switched off
  interface  the certificate language and term semantics shared with the boundary
  setting    fixed numbers and orders; candidates for the engine to tune later
  learning   pieces of the learners themselves
"""
from psolve.base_objects import Arena

ORIGIN = 'supplied: claims work, December 2026'
MODULI = ('mod3', 'mod4', 'mod5', 'mod7', 'mod8', 'mod9', 'mod11', 'mod13', 'mod16')


def item(name, layer, where, does, switch=None):
    return dict(name=name, layer=layer, where=where, does=does,
                switch=list(switch if switch is not None else ([name] if layer == 'search' else [])),
                origin=ORIGIN)


ITEMS = [
    # Stages of claims.search
    item('decisive', 'search', 'engine/claims.py:decisive',
         'Try small points first; one of them can decide the claim'),
    item('deep search', 'search', 'engine/claim_deep.py:deep',
         'Exhaustive search over splits to depth 3'),
    item('lookahead', 'search', 'engine/claims.py:lookahead',
         'Last stage: compare every move by one step of lookahead'),
    # Moves that propose a split from an obstruction
    item('residue', 'search', 'engine/claims.py:residue', 'Stride so that coefficients vanish modulo the divisor'),
    item('scan', 'search', 'engine/claims.py:scan', 'Find a modulus with no solutions, then stride by it'),
    item('shift', 'search', 'engine/claims.py:shift', 'Cut at the shortest prefix after which a sign is fixed'),
    item('bisect', 'search', 'engine/claims.py:bisect', 'Halve the largest finite axis'),
    item('peel', 'search', 'engine/claims.py:peel', 'Cut a growing prefix from the least explored axis'),
    item('order', 'search', 'engine/claims.py:order', 'Compare two coordinates, preferring the least negative weight'),
    item('parity', 'search', 'engine/claims.py:stride_by', 'Stride by 2'),
    item('third', 'search', 'engine/claims.py:stride_by', 'Stride by 3'),
    item('fixed moduli', 'search', 'engine/claims.py:one_modulus', 'Try one fixed modulus from 3 to 16', MODULI),
    # Primitive steps of the deep search
    item('primitive order', 'search', 'engine/claim_deep.py:primitives', 'Every ordering of two live axes'),
    item('primitive cut', 'search', 'engine/claim_deep.py:primitives', 'Cut each live axis at 1'),
    item('primitive stride', 'search', 'engine/claim_deep.py:primitives', 'Stride each live axis by 2'),
    # The engine's own copies of the arguments that settle a cell
    item('termwise', 'search', 'engine/claims.py:Cell.plain', 'Bound each negative term by the box corners'),
    item('squares', 'search', 'engine/claims.py:squares', 'Exact test that a quadratic is a sum of squares'),
    item('even squares', 'search', 'engine/claims.py:Cell.positive',
         'The squares test on the even and negative terms alone'),
    item('exchange', 'search', 'engine/claims.py:Cell.exchanged', 'Use a range hypothesis as a new coordinate'),
    item('gcd', 'search', 'engine/claims.py:Cell.equal', 'An equation with a constant not divisible by the gcd fails'),
    # Keys for invented moves
    item('outline', 'search', 'engine/claim_policy.py:outline',
         'Describe an obstruction (powers, symmetry, evenness) to file and find templates'),
    # Not switched off
    item('split language', 'interface', 'boundary/box.py', 'Certificates are trees of cut, stride and order splits'),
    item('term semantics', 'interface', 'engine/claims.py:point', 'Integer evaluation of the term language'),
    item('boundary arguments', 'checker', 'boundary/box.py',
         'Termwise bounds, exact quadratic sums of squares, gcd, hypothesis substitution'),
    item('move order', 'setting', 'engine/claims.py:CHOICES', 'Default order of moves for each obstruction'),
    item('moduli list', 'setting', 'engine/claims.py:MODULI', 'Moduli 3, 4, 5, 7, 8, 9, 11, 13, 16, 25, 27'),
    item('small-point reach', 'setting', 'engine/claims.py:decisive', 'Points tried per axis: 400, 40, 12, 6'),
    item('stage shares', 'setting', 'engine/claims.py:search', 'A quarter for small points, then equal shares'),
    item('deep depth', 'setting', 'engine/claim_deep.py:DEPTH', 'Depth 3'),
    item('library size', 'setting', 'engine/claim_deep.py:LIMIT', 'At most 32 templates'),
    item('macros per cell', 'setting', 'engine/claim_deep.py:MACROS', 'At most 4 composed templates per cell'),
    item('strategy features', 'learning', 'engine/claim_strategy.py',
         'Rules over vars, low, high, sym, mixed, even, homog; off by default'),
    item('policy thresholds', 'learning', 'engine/claim_policy.py:ENOUGH', 'Evidence needed before a learned order is used'),
]

ABLATABLE = [x['name'] for x in ITEMS if x['switch']]


def find(name):
    return next(x for x in ITEMS if x['name'] == name)


def switches(name):
    """The names to put in claims.OFF to remove one item."""
    return set(find(name)['switch'])


def records(arena=None, usage=None):
    """Every item as a B record, with usage counts when given."""
    arena = arena or Arena()
    out = []
    for x in ITEMS:
        row = dict(x)
        if usage is not None:
            row['fired'] = sum(usage.get(label, 0) for label in labels(x))
        out.append(arena.datum(row))
    return out


def labels(x):
    """The names under which claims.FIRED and the search evidence count this item."""
    if x['layer'] != 'search':
        return []
    if x['name'] in ('decisive', 'deep search', 'lookahead'):
        return ['stage '+{'deep search': 'deep'}.get(x['name'], x['name'])]
    if x['name'].startswith('primitive ') or x['name'] in ('termwise', 'squares', 'even squares', 'exchange', 'gcd'):
        return [x['name']]
    if x['name'] == 'outline':
        return []
    return ['move '+n for n in x['switch']]
