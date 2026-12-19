# Learning what to observe

The [framework audit](FRAMEWORK_AUDIT.md) identified a gap in the finite counter. Its old search can propose a comparison with the last time a value is read. The compiler computes that time for it. The experiment here asks whether PSolver can construct the observation itself and transfer it to a second counter.

## How a conflict exposes missing information

Imagine that position 1 appears in two constraints. One pattern reads pairs (0, 1) and (1, 3). Another reads (1, 4) and (1, 3). Immediately after step 3 the old inputs in both cases are step 3, position 1 and frequency 2. The first pattern can discard position 1. The second needs it again at step 4.

Any deterministic rule using only those three inputs gives the same decision in both cases. It can store an extra value safely. It cannot always make the exact minimal decision. This is a limit on the available information, even if search time were unlimited.

[The learner](../engine/observe_search.py) starts with one practice problem. It changes one position in a constraint at a time and looks for opposite decisions with identical inputs. These are internal read patterns. The original problem stays fixed. The learner then tries a new scalar computed from the raw constraints. If that scalar also agrees on a conflicting pair, the learner can reject it before trying any downstream comparison. A scalar that separates one pair can still fail elsewhere.

## What changes inside the solver

The [observation language](../engine/observations.py) has 143 ways to filter rows, measure them and aggregate their values. It can pair a proposed observation with 18 comparisons. Both parts compile into B expressions. The available operations include membership, length, totals, minimum and maximum. The interpreter uses zero for an empty aggregate. The input contains positions in assignment order.

For example, select the rows containing a position, take the largest position in each row and then take the largest of those results. Keeping the current value while the step is less than that number reconstructs the last-read rule. Every later use implies a row with a larger position. Conversely, a larger position in such a row means that the row is still pending. An isolated position can be dropped immediately. This argument explains the rule for arbitrary finite scopes, beyond tests on particular inputs.

The saved file contains two short recipes, a format version and an identifier. It carries no counts or training cases. The receiving code checks the grammar and digest, rebuilds the B programs and simulates the whole deletion schedule. Values disappear irreversibly. Each constraint must still find every input when it runs. A valid digest alone cannot make an unsafe schedule acceptable.

- [Finite projection](../engine/interfaces.py) converts scope coordinates to positions for the chosen assignment order. Its ordinary last-read table and predicate book are bypassed for projected folds using the observation.
- [Quotient counting](../engine/partition_count.py) uses scopes after coordinate substitution and grouping. The same recipe is rechecked on each reduced problem in place of that counter's handwritten last-read table.

Use [the training and replay instructions](../harness/observations/README.md). Pass `--observation FILE` to activate the saved program. Add `--discover` to enable the partition route. Other solver routes remain available. Omit the observation to return to the previous policy. In Python, pass the dictionary returned by `observations.load(path)` as `observation` to `solve.run`. The observation file is separate from the set-operation library.

## Why a second probe can matter

Suppose every constraint through a particular coordinate finishes at the same step. A program that takes the **earliest** completion and one that takes the **latest** can agree throughout practice. A new scope ending earlier than another can expose the error. The runtime check rejects a premature deletion before the counter uses it.

The [follow-up](../harness/observations/refine.py) tests whether such a failure can be found during training. It checks a bounded set of additional edits against the first program. On the first missing read it adds that schedule to training and refits, keeping the original obligations. Compare with always adding an example and with freezing the first fit. Count the cost of checks that find nothing. The follow-up is an experiment and does not silently modify a saved observation.

## Limits and next question

The engine can construct a distinguishing observation within a supplied language. The developer supplied the notion of a read, the minimal-storage training objective, the edit operation, search order, grammar, independent safety check and follow-up policy. Generalising across two counters that share a read-scheduling problem is narrower than discovering a new mathematical domain. A short rule in the B interpreter may also cost more than direct Python execution.

The first successful expression can depend on example order. Report distinct learned programs alongside the number of training starts. Compare collision screening with ordinary fitting on identical data. Compare the usefulness of generating a probe against fitting on the original single pattern. These comparisons answer different questions.

**Follow-up. [Can the engine decide when another probe is worth its cost?](PROBING.md)** One test would keep several equally successful expressions and search for an edit on which they disagree. Compare that policy with a fixed probe allowance and no additional probing under the same work cap. An independently evaluated gain from changing the probing policy would be stronger evidence than another successful fit. Establish who constructed the policy before making a claim about improvement of the learner.
