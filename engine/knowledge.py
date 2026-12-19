"""What the engine learns from its own experience (BASELINE B7, F12, F15).

Knowledge is the small-cases learner's carried state, the same things CP84's Campaign.transfer() carries
between campaigns:

    library   abstracted programs from earlier fits (packed B), tried first on a new sequence
    wins      per strategy, how often it produced a fit
    expense   per strategy, how much work it has cost

build() learns from small-case sequences the engine collected on training problems, starting from what it
already knew. The engine never sees reference answers here: only its own sequences of small cases.
"""
from collections import Counter

from psolve.b_streams import Streams

LEARN_PER_SEQUENCE = 4_000_000     # declared seed: training work allowed per sequence when learning
STEP_CAP = 4_000_000


def empty():
    return dict(library=[], wins=[], expense=[], sources=0)


def campaign(observations, knowledge):
    """A learner for these observations, starting from the knowledge (or from nothing)."""
    s = Streams(observations)
    if knowledge:
        s.library = list(knowledge['library'])
        s.wins = Counter({(f, k): v for f, k, v in knowledge['wins']})
        s.expense = Counter({(f, k): v for f, k, v in knowledge['expense']})
    return s


def build(previous, sequences):
    """Learn from these sequences. Returns (knowledge, training work)."""
    previous = previous or empty()
    seqs = [tuple(x) for x in sequences if len(x) >= 6]
    unique = sorted(set(seqs))
    if not unique:
        return dict(previous), 0
    s = campaign([list(x) for x in unique], previous)
    budget = LEARN_PER_SEQUENCE * len(unique)
    while s.cost < budget and s.step(True, max(1, min(STEP_CAP, budget - s.cost))):
        pass
    k = dict(library=list(s.library),
             wins=sorted([f, k, v] for (f, k), v in s.wins.items()),
             expense=sorted([f, k, v] for (f, k), v in s.expense.items()),
             sources=previous.get('sources', 0) + len(unique))
    return k, s.cost
