# Research through the coordinated worker

The worker can now solve guarded Boolean processes, choose a minimum-price
repair under four finite contracts and test exact graph pruning. All use
the existing graph of questions and RC database. A question with the same
content can reuse its answer after restart. A paused question can be retried
with a larger budget. A timeout carries no impossibility claim.

## Try it

Run from the repository root with Python 3.12.

```sh
mkdir -p scratch
python3 solve.py rc --db scratch/hub.db --mode hub --ask harness/questions/relay.json --budget 30000
python3 solve.py rc --db scratch/hub.db --mode hub --ask harness/questions/repair.json --budget 30000
python3 solve.py rc --db scratch/hub.db --mode hub --ask harness/questions/independent.json --budget 30000
python3 solve.py rc --db scratch/hub.db --workspace
python3 solve.py rc --db scratch/hub.db --mode hub --study --rounds 2 --budget 60000
```

Look at `node.answer` in the first three receipts. The relay has four
parity masks, 1, 3, 7 and 15. The repair buys option 2 for a total of 3.
The graph has a feasible independent set of weight 14. Use
`--question KEY` to inspect a child listed in `needs` or a certificate
listed in the workspace.

With `--mode hub --study`, the scheduler gives pending question, Shape and
Inquiry queues separate shares of the remaining budget each round.
Earlier unused work flows to later queues. The native solvers own their
continuation data. The coordinator checks the bill before the database
transaction commits. An explicit `--ask` stays in the question graph.
The hub now runs by default. The [earlier controls](HUB.md#default-and-controls) remain available.

## Guarded rules

A `clock` question asks whether a function F exists whose value before
each move minus its value after that move equals the move's price. An
answer proves the drop on all legal moves. Remaining cost also depends
on terminal values. A `coordinates` question asks only for the affine
change of coordinates in Theorem R4 of the supplied foundations paper.

A subject has an integer `bits` and a list of `rules`. Number bits from zero,
least significant first. All masks are nonnegative integers. Each rule has
disjoint `ones` and `zeros` masks, a nonzero XOR edit `flip` and a positive
integer `price`. An optional `count` of the form `[mask, k]` requires exactly
k ones in another disjoint group. Other starting bits are free.

- The supplied affine checker groups edits by mask, requires one distinct
  mask per bit and computes the dual parity rows. It checks constancy on
  every guard, including partial count slices, and checks each row against
  every mask. Prices within a group must agree for a weighted sum. This
  test handles up to 256 bits within the question size and work limits.
- A failed affine test leaves the general question open. With the default
  clock strategy, a failed test or inconsistent group prices lead to a
  finite rational search on at most 10 bits. Larger unsupported searches
  return a blocked question. `fixed`, `ranking`, `construction` and
  `shuffled` request the finite search directly.
- Two plugins alternate in the hub. The fitter checks the tentative law
  on the original moves. A failed equation yields a signed combination
  that annihilates the current features. The constructor uses its nonzero
  state weights to isolate a product, then checks lower degrees on the
  varying bits first (R2 and R3). The fitter checks the pivot, updates
  the inverse and replays again. Exact rational arithmetic is used.
- Each returned term is `[mask, numerator, denominator]`. Its product is 1
  when all masked bits are set. A negative result contains a combination
  of edges `[start, end, price, numerator, denominator]`. It cancels every
  state's contribution but has nonzero combined price. The independent
  benchmark checker reconstructs legal transitions by scanning states.

The engine receives the guarded process and the exact-drop goal. It does
not infer those from prose. The developer supplied the grammar, affine
test, price law, discovery algorithm and certificate format. The worker
constructs the coordinates, exact products, coefficients and certificates.
Prior solved product laws can inform ordering on later clock questions.

## Minimum-price repair

Use `kind="repair"`, `contract`, `subject` and a nonnegative integer
`prices` list with one entry per optional item. All subjects contain
`base` and `options` lists and the additional field below. At most 16
optional items are supported. Indices in `chosen` are zero-based.

| Contract | Additional field | Item | Failure that guides the next purchase |
| --- | --- | --- | --- |
| `expressibility` | `target` truth table | Boolean truth table of arity 1 to 3, inputs ordered lexicographically | A closed relation containing the projections and excluding the target |
| `linear_correction` | `target` integer vector | Column of the same height | A rational combination annihilating the selected columns with nonzero target pairing |
| `updateability` | `actions` successor maps | Observation column indexed by state | Equalities in a failed deletion trace |
| `action_choice` | `allow` sets of replies per state | Observation column indexed by state | A group with equal readings and no common action |

Purchasing gives availability. For updateability the base columns must
survive and optional ones can be discarded. For decisions the worker
checks its program on every original row. Each failed purchase produces
a necessary set of alternatives. For example, an update repair must break
at least one relevant equality in the deletion derivation. Requiring a
specific pair could remove a valid solution.

The search solves the accumulated minimum-price hitting problem from
scratch on every new cut, so earlier choices can be reversed. Under
Theorem 24 the first feasible minimum is globally cheapest within this
catalogue. An empty cut certifies infeasibility in that catalogue.
The price-independent checker is a shared child question. Only an
identical ordered subject and contract can reuse a cut. Changing prices
can therefore lead to a different solution without redoing earlier
checks. See `tests/test_repairs.py` for executable examples of all four.

## Exact pruning

An `independent` question takes `weights` and undirected vertex-index
`edges`. It considers taking or skipping each vertex. Rows with equal
blocked futures merge. An additional comparison can delete X in favor
of Y only when Y's score advantage covers the weight of all future
vertices blocked by Y alone. Skipping a comparison retains the row.
The adaptive mode allows four comparisons when at least one quarter of
the previous layer's tests succeeded, one when at least one sixteenth
succeeded, and zero otherwise. After a skipped layer it probes again.

The new test uses 48 seeded 20-vertex graphs across six structures.
All variants matched independent include-or-exclude enumeration. Work
here is the search and reconstruction meter, excluding fixture generation
and the external oracle. These are separate graphs from the paper.

| Mode | Generated | Metered work |
| --- | ---: | ---: |
| `mask` (default) | 19,616 | 24,959 |
| `four` | 8,665 | 118,468 |
| `full` | 7,355 | 226,200 |
| `adaptive` | 10,942 | 70,578 |
| `governed` | 18,608 | 29,563 |

The new subset route uses `governed` when the initial bounds disagree.
With at least 16 rows and four future vertices, it can compare against one
high-scoring row without sorting. The scan costs at most twice the row
count. If the estimated savings from dropped rows fall short, it waits
until the next fourth layer to sample again. Work fell by 58.1% against
`adaptive`. Mask merging alone still used less work.

Adaptive checks cost less than the full scan. On these small instances,
mask merging alone wins on total work. The adaptive policy remains optional.

## Four-arm results

The [primary protocol](../harness/questions/CLOCK_PROTOCOL.md) froze the
source fingerprint and budgets before drawing a seed. Each family has
eight test cases at 5 to 8 bits, held out from training on 3 and 4 bits.
The primary score averages verified fractions over families. Each arm
gets 520,000 units and 20 wall seconds per family. Setup is repeated for
each family. Frozen work includes generation, reload, failed searches and
independent verification. The worker counts abstract operations. The
subprocess timer also includes startup and shutdown. Individual timings
vary with machine load. No run exceeded the wall limit.

| Primary | Verified | Abstained | Setup | Frozen | Total | Seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Fixed | 33/40 | 7 | 160 | 1,400,192 | 1,400,352 | 2.72 |
| Ranking | 33/40 | 7 | 22,835 | 1,399,470 | 1,422,305 | 2.72 |
| Construction | 33/40 | 7 | 22,835 | 1,388,464 | 1,411,299 | 2.76 |
| Shuffled | 32/40 | 8 | 22,835 | 1,400,337 | 1,423,172 | 2.59 |

All four solved all blocks, swaps and incompatible cases, and 4/8 price
cases. On forests, fixed, ranking and construction got 5/8 and shuffled
got 4/8. The training sample produced zero preference for edit frequency
and kept the original degree order. This limits the ranking comparison.
The construction arm reduced proposal visits from 13,822 to 7,318 versus
fixed, with no increase in verified cases. It saved 11,728 frozen units
but paid 22,675 extra in setup. Under a constant mix and identical reuse
costs, that difference would break even after about 1.94 batches. No
such repeated deployment was measured.

The [exploratory follow-up](../harness/questions/CLOCK_FOLLOWUP.md) kept
the first result intact. It added one training example with an inactive
variable, yielding a positive preference for active coordinates, drew new
instances and added a fifth arm using the worker's supplied affine check.
These families had already been inspected.

| Follow-up | Verified | Abstained | Setup | Frozen | Total | Seconds |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Fixed | 31/40 | 9 | 160 | 1,386,257 | 1,386,417 | 2.71 |
| Ranking | 31/40 | 9 | 25,680 | 1,387,178 | 1,412,858 | 2.77 |
| Construction | 31/40 | 9 | 25,680 | 1,380,048 | 1,405,728 | 2.77 |
| Shuffled | 32/40 | 8 | 25,680 | 1,386,492 | 1,412,172 | 2.83 |
| Automatic | 36/40 | 4 | 160 | 897,766 | 897,926 | 1.86 |

The only paired success differences were on forests (3, 3, 3, 4 and 8 of
eight, respectively). In both draws all price cases at 7 and 8 bits
remained unresolved. No incorrect certificate was accepted or submitted
to the independent grader in either draw. The automatic path used 35.2%
less work than fixed on the follow-up. It uses a supplied theorem.
The evidence does not establish that autonomous construction beats ranking
or shuffled guidance. The measurements cover guarded processes only.
The general RC worker uses the hub. These guarded-process results concern only the specified questions.

### Reproduce

Use fresh output paths. The [primary receipts](../harness/questions/results/guarded.json)
and [follow-up receipts](../harness/questions/results/guarded-followup.json)
include the exact seeds, per-job ledgers, hashes, family differences and
certificates. A fresh replay matched all fields except elapsed time.

```sh
python3 harness/questions/clock_compare.py --seed 4195234261674990022 --out scratch/clock.json
python3 harness/questions/clock_followup.py --seed 511189034623010107 --out scratch/clock-followup.json
python3 -m unittest -v tests.test_repairs tests.test_clock
sh tests/run_all.sh
```

The archive tests check the source fingerprints of the experiments. Keep
the original revision to reproduce this draw. If the measured code changes,
freeze a new protocol and keep its results separate.
