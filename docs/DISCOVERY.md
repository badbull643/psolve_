# Reusable programs for finite sets

Can an operation constructed while solving one task help build another operation on a different representation? This experiment isolates a small part of that question. It uses the CPU, Python 3.12 and the standard library. The main solver and the earlier invention mode keep their defaults.

## Use a library

Run from the repository root. Choose a new directory for each campaign. The first command builds a library from ungraded practice inputs. The remaining commands inspect or use the resulting state.

```sh
python3 harness/discovery/campaign.py --out scratch/campaign
python3 harness/discovery/verify.py scratch/campaign
python3 solve.py scratch/campaign/draw00.json --discover --budget 1000000 --max-submissions 0
cp scratch/campaign/memory.json scratch/working.json
python3 solve.py scratch/campaign/draw00.json --memory scratch/working.json --budget 1000000 --max-submissions 0
```

Use a separate working copy so the campaign stays reproducible. A nonexistent memory path starts empty. The CLI saves new locally verified programs from completed constructions. No external grade is needed to store a Boolean identity. A refused submission leaves the prediction in the route record. The Python interface accepts a memory dictionary. Call `mask_programs.learn` explicitly after solving to update it, or omit that call for a frozen test.

## What is supplied and what is acquired

The [existing invention route](../engine/invention.py) probes the incumbent. On a witnessed failure it still tries its existing repairs first. A supplied type check selects the interpreter. Two interpreters use set operations.

* [Integer pairs](../engine/mask_relations.py) clips each row against affine bounds and compiles universally quantified residue tests into sets of excluded pairs. A truth-table test determines whether rows with no matching residues can be skipped. A mask is an integer whose individual bits represent possible values of the second coordinate.
* [Reciprocal assignments](../engine/mask_cover.py) recognizes involutions on zero-based integer intervals. A choice covers either a fixed point or two reciprocal positions. Both orientations of each candidate are tested against quantified comparisons. Choices sharing a vertex or violating a constraint conflict. The solver branches on a required position, splits disconnected components and combines their count distributions to enforce an optional additive count. A memoized union records the vertices and conflicts touched by a set of choices.

I supplied those representations, their algebra, the search procedure, the library policy and the checks. They deliberately address failures visible in the development suite. The engine gets no task identifiers or answers as search features. A separate [partition search](REPRESENTATIONS.md) now handles some of the counting problems outside these two interpreters, including the binary necklace development case. Use the earlier [set operation revision](https://github.com/badbull643/psolve_/tree/b49b0cf964b6917dc3fcd4adf4828bd0e8fda16e) to reproduce the original historical comparison.

The [shared synthesizer](../engine/mask_programs.py) gives each distinct comparison an input port. It evaluates the scalar predicate on every Boolean assignment and searches for a program computing the set of counterexamples. It enumerates by size over AND, OR, NOT and acquired operations. Expressions with identical truth tables share a representative. An acquired operation can take newly constructed expressions as inputs. Its expanded B program is checked on the entire Boolean space before use and charged for the gates it executes. The stored record includes the program, digest, immediate dependencies, input count, truth table, search cost and origin task digest.

A program can be valid and still make future search slower. The [first version](https://github.com/badbull643/psolve_/commit/0b8d4bd9aeb09965c83223f069879fb467a13515) tried every learned operation. The [follow-up](https://github.com/badbull643/psolve_/commit/dc085aa62f2f51597563a391959928406f26a056) first checks whether any assignment of its ports preserves the information needed by the new goal. This change was written by the developer after running the first campaign.

### Why the information test works

Let a Boolean target be f(x, y) and a candidate summary of some inputs be g(x). A replacement h(g(x), y) exists exactly when any two rows with equal g(x) and equal y have equal target values. Necessity follows by applying h to identical arguments. For sufficiency, define h on each occupied class by the common value and choose either value elsewhere. The engine checks all rows and records collisions when the test fails.

A collision refutes only that particular replacement. An overlapping construction that also reads x could still be useful. Screening is a search heuristic. The external checker, grading, declared semantics and budgets remain fixed.

## Evidence and limits

Follow the [paired protocol](../harness/discovery/PROTOCOL.md). Compare the incumbent, a direct implementation of the input predicate, synthesis with empty memory and synthesis with an acquired library. Inspect work inside the invention route and the entire ungraded run separately. A zero-submission run can continue to other routes after a correct candidate. Include the two practice runs when assessing the cost of learning.

```sh
python3 harness/discovery/return_trial.py --out scratch/return
python3 harness/discovery/ablate.py --out scratch/first-only
```

The second command is a post-hoc dependency check. It learns only from the first practice problem, then repeats the entire size grid. Compare its candidate counts and answers with the two-operation condition. Programs used in a trace need not be necessary to get the answer.

Current limits include four distinct Boolean inputs, bounded circuit size, 64 library entries, two integer axes with at most 65,536 points each, and zero-based permutation domains of at most 40 positions. A search overrun can fall back to the original predicate. Work counts are implementation estimates, including charges for packed words. Local Boolean verification does not certify the entire compiler. Whole-task answers are classified as computed and checked separately. Tests use brute-force small domains, malformed state, unsupported inputs and budget exhaustion.

These trials measure composition on related, developer-designed tasks. They do not establish unrestricted mathematical invention, an engine-written improvement to the learner or a Stage 1 pass. The next test should use independently chosen predicates beyond this curriculum and compare against stronger direct simplification. A meaningful further discovery would be an engine-generated representation that removes the need for a supplied interpreter.
