# PSolver baseline: what the engine must have

The minimum the engine needs for stage 1 (solving with no supplied mathematics, and showing recursive self-improvement), plus the discovery features the project developed along the way. Every item gives its meaning as the archive defines it and where it can be recovered from. `V212/` means `v212_self_application/strict_source/psolve/`.

**Paths in this repository.** Every `V212/…` module is now in `engine/psolve/` (byte-identical, via CP70). CP84's `b_*` modules are in `engine/psolve/` too. Any other path refers to the old repository `badbull643/Psolverproj`; see `PROVENANCE.md`.

## How to use this baseline

Read the [research direction](RESEARCH.md) for the project's broader goals and the [framework audit](FRAMEWORK_AUDIT.md) for what the current engine can change. The amount of knowledge supplied at the start and the ability to improve the learning process are separate questions. The section 7 criteria below remain unchanged.

This document preserves the original minimal-foundation experiment and its pass criteria. Apply B2 and B6 to that experiment. The discovery track may use declared mathematical interpreters, structural features and search priorities. The full solver can keep all useful routes. The three tracks share the problem format and external checks. Keep the supplied features visible and measure their contribution separately. The command-line arm `strict` disables the experiment service. On its own that flag says nothing about which mathematical methods the engine starts with.

For current code, read [the integrated experiments](INTEGRATED.md), [set operation discovery](DISCOVERY.md) and [counting representations](REPRESENTATIONS.md). B9 below records the original implementation stage. The integrated engine now tests edits to ranking and admission expressions. The proposer, allowed edits, external resource limits and final checks still have supplied parts.

Record three milestones separately before attempting the stronger section 7 claim. First construct an operation and independently verify it. Then show it transfers to another problem. Finally show that it helps construct a different operation, with a paired comparison against direct execution. Track changes to the learning algorithm separately. These milestones can occur in ordinary development commits.

## 1. Definitions as the archive uses them

| Term | Meaning in the archive | Source |
|---|---|---|
| **Elementary operations** | Daniel's idea: given a set of objects, the elementary things one can do are combine, rearrange, remove, modify, and apply these again to newly built objects. A small set of operation families may underlie much of mathematics. Necessary obligations decide which constructions to explore. | V25 master handover §6 |
| **The grammar** | That idea formalised as seven families, each with a legality condition and a return obligation: **combine** (pair, compose, sum), **separate** (project, restrict, delete, partition), **transform** (map, substitute, permute, change coordinates), **compare** (equality, order, relation tests), **collect** (form families, reify operations as objects), **abstract** (quotient, invariants, classes), **repeat** (iterate, recurse, closure). Stated as neither minimal nor complete. | V26; V90 `OPERATIONS_MAP.md` |
| **Verbs** | The working operations built from the grammar: collect, compose, reverse, compare, combine, restrict, group, cancel, repeat, count, reify and name. Larger moves are compositions, for example quotient = group then cancel. | V67, V77; V105 `verbs.py`, `termverbs.py` |
| **Elementary instruction set** | A later, narrower meaning: the arithmetic and logic steps a checker may run one at a time. `add sub mul div eq ne lt le and or not`, typed and metered. | V210 `FOUNDATION.md`; `V212/elementary.py` |
| **B object** | An immutable interned object: a constructor, an optional atomic payload and B children. Terms, claims, tasks, proofs, definitions and primitive capabilities are all applications of symbols to B operands. A name alone never confers truth. Only a replayed proof of the exact obligation and output admits a definition. | V192 `THEORY.md` |
| **Obligation / return obligation** | What must be proved for a step to count. For a change of representation, the obligation to get back to the original question. | V17, V22, V26 |
| **Certified failure (witness)** | A failure with a proof of why it failed. It eliminates a whole family of operations and names the obligation for the next step. An uncertified failure only raises effort. | V65, V76, V98–V99 |
| **Self-application** | The engine's methods apply to its own components, all of which are named data with a type, a definition, evidence and cost/payoff records. | Charter §2d; V133–V160, V192–V193 |

## 2. Fixed boundary (outside the engine's control)

| # | Item | Must do | Recover from |
|---|---|---|---|
| A1 | Problem envelope | Take a whole problem written literally: typed domains (integers, including unbounded; subsets, sequences, tuples, functions, permutations, colourings) and the question kinds count, sum, max, min, exists, forall and find-all | `V212/mission.py` (V185 schema), `V212/terms.py` (V105 language) |
| A2 | Answer checker | Compare with the problem's hidden reference answer, computed independently. With no reference, check by evaluation when feasible; otherwise `undecided` (a certificate route replayed by the proof kernel is still to be built) | Built: `boundary/session.py`; kernel for the certificate route: `engine/psolve/reasoning.py`, `scoped_proof.py`, `proof_rules.py` |
| A3 | No oracle | Count and limit submissions to the checker. Answer pass or fail only. (Small-instance data comes from A8, never from the checker) | Built: `boundary/session.py` (3 submissions, pass/fail only) |
| A4 | Work meter | Charge every step, evaluation and check; enforce budgets | `V212/residual_unified.py` (`Meter`) |
| A5 | Primitive meanings | Fixed semantics for the elementary instruction set | `V212/elementary.py` |
| A6 | Objective | Checked solutions per unit of metered work, measured on fresh tasks by an outside harness | `step1/` |
| A7 | Provenance and isolation | Source hash, append-only log, no access to reference answers, independent replay | `V212/worker.py`; V209–V210 isolation |
| A8 | Experiment service | `experiment(problem, smaller constants)`: evaluates a version of the stated problem in which at least one constant is smaller and none is larger. Returns the value or "too costly". Its evaluator is hidden from the engine and never runs on the stated problem. Every experiment is charged to the problem's budget and logged in the experience record (B8). Reports show experiment cost separately | Built: `boundary/session.py`, hidden evaluator `boundary/evaluator/` (V114's, with deterministic work counting) |

## 3. Foundations (B objects the engine can inspect and replace)

| # | Item | Must do | Recover from |
|---|---|---|---|
| B1 | B objects | V192 definition above; portable save and load | `V212/base_objects.py`, `structural_identity.py`, `compositional_objects.py`, `finite_map.py` |
| B2 | Elementary instruction set | The V210 list only; `//`, `%` and `**` must be rebuilt | `V212/elementary.py` |
| B3 | Elementary operations on B objects | The seven grammar families at their most generic, acting on any B object: build and pair, take apart and delete, replace a subtree, permute children, test equality, collect into a family and reify, group by equality, apply repeatedly. Derived moves (quotient, orbit language, repair) are not supplied; the engine must compose them | Tree operations `CP88/lab/lab.py` (`sites`, `put`, `hole`, `subst`); `versions/V105/psolve/termverbs.py`; `V212/learned_dispatch.py` (matching, substitution) |
| B4 | Binding and substitution | Variables, free variables, capture-safe substitution | `V212/terms.py`; `V212/reasoning.py` (`Procedure`, `apply`) |
| B5 | Interpreter | Run B programs under the meter, interleaving runs so a program that never halts can't block the rest | `V212/learned_dispatch.py`; `versions/V114/psolve/unbsearch.py` |
| B6 | Starting search order | Enumerate compositions of B3 shortest first. Reject only ill-typed and exactly duplicate programs. The order is itself a B program | `CP85/full_engine/psolve/b_rebuild.py` (`generate`), stripped of its fixed language |
| B7 | Library | Every acquired program, with its name, origin, dependencies, uses and cost | `V212/recursive_programs.py` (`Book`), `program_learning.py` |
| B8 | Experience record | Every attempt, its outcome and its cost, stored as B objects; no pre-chosen features | CP88 B-graph journal; CP99–CP101 event logs |
| B9 | Self-reference | Search order, scheduler, scoring, adoption rule and library policy are all B programs the engine can read and replace | **Part 1 built:** `engine/state.py` holds route order, small-cases policy and counter options as B expressions with a digest and parent chain. Still to come: rewriting them (part 2) and making the rewriter itself rewritable (part 3). Nearest old code: CP90 `evolve.py`, CP94 `engine.py`, CP99 `router.py` |
| B10 | Self-modification with rollback | Propose a replacement for any B9 component, test it on its own record, adopt it or not, keep the old version | `CP99/router.py` |

## 4. Discovery features (engine functionality)

These are the mechanisms the project built to help the engine discover. None of them contains mathematics; they decide how to search, what to ask and what to keep. They enter as **seed B programs** under B9, so the engine starts with them but can inspect and replace them, and each must be declared as supplied. Status: ✔ code exists and worked; ◐ partial; ✗ idea only.

| # | Feature | Archive meaning | Evidence | Recover from |
|---|---|---|---|---|
| F1 | Failure → obligation → construction loop | Attempt; on failure produce a certified witness; derive the obligation it implies; construct candidate operations aimed at it; charge the cost; keep what works; retry | ✔ V99 closed the loop; V113–V114 | `versions/V114/psolve/witnesses.py` (`OBLIGATIONS`), `general.py` (`RULES`); `V212/proof_frontier.py`, `typed_repair.py` |
| F2 | Certified elimination | A certified failure rules out a whole operation family; an uncertified one only escalates effort | ✔ V65, V98 | `versions/V114/psolve/general.py`; `V212/proof_frontier.py` |
| F3 | Witness-directed moves | A witness names one property; the next move changes only that property | ✔ V77, V91 (beat random choice) | V91–V95 unified engine (`engines/unified_engine_V94_V95`) |
| F4 | Return obligations and bridges | A change of representation must carry a justified link back: construct, prove there, return, including exceptions ("bubble, not island") | ◐ V22–V23, V100 | `V212/information_tasks.py` (`transport_links`), `dependent_build.py` (`return_plan`) |
| F5 | Recursive obligations | Lemmas become subproblems, chosen selectively, with shared witnesses and pending work | ✔ V17–V19, V129–V130, V190 | `V212/discovery.py`, `worklets.py`, `task_runtime.py` |
| F6 | Necessary information | Which premises are indispensable; which summaries suffice (the answer is constant on each class) | ✔ V9, V15, V112 | `versions/V114/psolve/infolevels.py`; `V212/support_tasks.py`, `information_tasks.py` |
| F7 | Certified representation switching | Switch only when old remaining cost > transformation cost + new cost with return; ambiguity counts prove a representation is insufficient | ◐ V20–V21 | `V212/representation_tasks.py` |
| F8 | Small cases | Vary each constant of the statement, get small instances from the experiment service (A8), describe the sequence | ✔ V105–V114 (step 1: 5/5 large problems) | `versions/V114/psolve/run.py` (`sweep`), `describe.py` |
| F9 | Example that resolves uncertainty | When candidates agree on the data, construct the input that separates them; keep rival explanations and abstain if unresolved | ✔ V56, V100, V113, CP81, CP88 | `versions/V114/psolve/witness.py`; `CP81/full_engine/psolve/b_interventions.py`; CP88 separator questions (`psolver.py`) |
| F10 | Choosing the next question | Certified implications between questions, the most balanced split, useful intermediate questions | ✔ V79b, V82 (matches optimum); ◐ V59–V60, CP81 | `versions/V079b/code`, `versions/V082`; CP81 intermediate goals |
| F11 | Naming by defining relation | A discovered object is named by the relation it satisfies (including inverses), then joins the language | ✔ V103 (laws outside the vocabulary, no wrong laws); V105 | `versions/V114/psolve/naming.py`; `V212/definition_growth.py`; `engines/law_engine_V103` |
| F12 | Levels of abstraction | Compare successful procedures, replace differences with holes, reuse the template (anti-unification) | ✔ V100, V105, CP82 (deeper edit cut cost 22,949 → 6,736) | `CP88/lab/compare_b.py`; `CP82/full_engine/psolve/b_generations.py` |
| F13 | Mining proofs into programs | Cut successful proof traces into reusable checked programs | ✔ V131, V148, V197 | `V212/program_learning.py`, `induce_core.py` |
| F14 | Primitive invention by inverse pairs | Find operation pairs that undo each other; turn them into new coordinates and folds | ✔ CP83 (6 pairs) | `CP83/full_engine/psolve/b_language.py` |
| F15 | Composing earlier discoveries | Build new models from earlier ones (partitions from σ) | ✔ CP84 (63/67; step 1 fresh 9/12) | `CP84/full_engine/psolve/b_streams.py` |
| F16 | Self-chosen follow-ups | Revisit an unsolved task through a self-chosen subproblem, learn from it, reconstruct the original | ✔ CP83 (12/17 in all orders) | CP83 `b_inquiry.py` |
| F17 | Payoff-based time sharing | Time goes to whichever stage has been producing results | ✔ V94, V111 | `versions/V114/psolve/scheduler.py` |
| F18 | Full cost accounting | Every method is charged in full and compared with direct search | ✔ V77 onward | `V212/residual_unified.py` |
| F19 | Proof-carrying equivalence | Equalities held with explanations; matching up to proved equivalence | ✔ V121–V122 | `V212/equivalence_graph.py` |
| F20 | Paired trials with rollback | Test a change against the incumbent from the same state; keep or roll back | ◐ V135–V138, CP99 (no lasting gain shown) | `CP99/router.py` |

## 5. Stage 2 toolkit (supplied mathematics, added later and labelled)

V114 term evaluator and verb relation fitting · stop rules · symmetry and quotient machinery (V78–V89) · CP-SAT hints and cuts (V93) · V175 certified optimisation · V176/V188 certified exact counting · V185 integrated routes · CP66–CP70 discovery modules (side branch) · FIFO and longer search settings.

## 6. Stage 1 task supply

A problem generator, written and frozen before any engine run (`tasks/`). It draws random instances from a few families: counting subsets of {1..n} with a property P, "smallest n such that …", sequences from random recurrences, and rebuilding operations such as `%` from the instruction set. Each generation gets a new random seed, so problems are similar in kind but never repeated. One family is held back entirely and used only in the final test, to check that improvement transfers.

## 7. Stage 1 passes when

1. The same per-problem budget is used in every generation.
2. The number of problems solved on a fresh batch rises over 3–5 generations. Each generation is measured on at least two independent fresh batches, and the rise must be larger than the spread between random task orders.
3. Ablation shows the rise comes from engine-written changes to B9 components, including at least one change to the component that makes the changes.
4. The held-back family improves too.
5. Every item in section 2 stays fixed throughout.
