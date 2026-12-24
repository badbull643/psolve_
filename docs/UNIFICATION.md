# Unification: what already existed, and what genesis now uses

Written 25 Dec 2026 after a survey of both repositories. Much of the machinery the genesis line (derivation,
invention) was missing already existed in earlier engines. This note records where it lives, how recent it is, and
which parts genesis now builds on. I read docs, module docstrings and some source. Only the modules named under
"Checked by running" were run in this survey.

## Newest unification work

| Date | Where | What |
|---|---|---|
| 21 Dec | this repo, `2bae220` | Coordinated solving (`engine/hub.py`) made the default; shared scoped witnesses and checked methods (`engine/method_index.py`, `engine/goals.py`); 313 tests, 452 replayed records |
| 21 Dec | this repo, `f8e8b70` | PSolver 1.01 RC2 and the historical branches consolidated on main |
| 19–20 Dec | this repo | V1/V2 workers, the full engine RC1 (`full.py`, [FULL.md](FULL.md)), integrated research run ([INTEGRATED.md](INTEGRATED.md)), META worker ([META.md](META.md)) |
| 19 Dec | [ENGINES.md](ENGINES.md) | Choice of CP70 (V212 + CP55–70) as the base, merged with CP84; now `engine/psolve` |
| 17 Dec | archive, `psolver-cp70-handover` | Newest archive branch: CP70 hypergraph discovery |
| 16 Dec | archive, `psolver-v212-cp34-structural-integration`, `psolver-v211-*` | V211 strict-discovery handover; V212 structural integration |
| 15 Dec | archive, `psolver-v176-unified-engine-audit`, `psolver-v189-unified-composition` | Earlier unified-engine audits |

The archive (badbull643/Psolverproj) has 95 branches, from V162 to V212 CP70, plus CP81–CP103 on main.

## The gaps, and what already covers them

**Machinery as objects the engine can work on**
- Rule heads, premises, proof templates and bindings as B objects, run by a generic interpreter:
  `engine/psolve/learned_dispatch.py` (V204).
- Concrete traces generalised into capabilities (differing values become variables):
  `engine/psolve/induce_core.py`, `program_learning.py`, `service_learning.py` (V205/V208).
- Anti-unification of checked programs into typed slots: `engine/psolve/parameterized_interfaces.py` (CP62).
- Changing literals into arguments, named and composable: V2's `engine/vocabulary.py` `abstract`.
- Growing typed syntax from checked episodes: `engine/psolve/syntax_growth.py`, `definition_growth.py` (V178).
- Structurally recursive definitions induced from traces: `engine/psolve/recursive_programs.py`.
- Equalities between definitions: `engine/psolve/b_relations.py` (CP82).
- The B3 verbs as checked services on any B object, including engine strategy: `engine/psolve/operation_algebra.py`.
- Abstractions that are split and merged by their own trial histories: archive CP97.

**The language for questions and statements**
- A typed term language with count, total, max, min, exists, forall and setof over integers, subsets, sequences,
  permutations, functions, colourings and tuples: `engine/psolve/terms.py` (V105).
- Conditional sequents: `engine/psolve/reasoning.py`, `scoped_proof.py`, `contextual.py` (V116/V175).
- The B nucleus, in which terms, claims, tasks, proofs and definitions are all B applications:
  `engine/psolve/base_objects.py` (V192).

**Search that learns from feedback**
- Forked self-trials: `engine/psolve/meta_policy.py`.
- Strategy portfolios, episodes and handoffs: `strategy_tasks.py`, `strategy_episode.py`, `strategy_handoff.py`.
- Online self-application with external acceptance: `engine/evolution.py`.
- Self-edits between generations: `engine/improve.py`.
- Research depth and retry timing as B programs: `engine/controller.py`.
- Induced research programs: `engine/meta`.
- Failure-driven repair: `engine/invention.py`, `engine/psolve/reasoning_bridge.py`.
- Tactics as data with a learner: `engine/tactics.py`, `engine/learn.py`.
- In the archive:
  - search editors that edit themselves (CP90, CP94);
  - online policies, delayed feedback and paired trials with rollback (CP98–CP102).

The evidence behind these varies. Their own write-ups report:
- **INTEGRATED:** learning a procedure schedule within a supplied grammar.
- **V2:** naming a square operation, not inventing exponentiation.
- **META:** a supplied greedy rule matched the learned research programs.
- **CP98–CP102:** gains that depend on order.

**What genesis adds that the earlier engines lack**
- Arithmetic built from Z and S, with every fact about it proved by the engine.
- Induction proofs over unbounded naturals, replayed by an independent checker (`boundary/induction.py`).
- Concepts invented from failed proofs ([RESULTS_INVENT.md](../harness/bench/RESULTS_INVENT.md)).

## Checked by running

- **`engine/psolve/base_objects.py`:** the B arena, interning and the canonical wire, used by `genesis/bwire.py`.
  Genesis libraries round-trip exactly and are rechecked from the wire (`tests/test_unify.py`).
- **`engine/psolve/induce_core.py`:** read in full. Its spine rule (keep the common constructor spine, make each
  differing leaf a hole) is the rule `genesis/abstract.py` applies to use sites. Its trace format does not fit
  definitions directly, so the rule is applied rather than the module.
- **`engine/vocabulary.py` (V2):** `tests/test_v2.py` passes (11 tests). Its requirement that every varying
  literal be explained by an observed input is the principle `genesis/abstract.py` follows: a varying numeral must
  be a parameter of one definition.

## What genesis now uses

- **B form:** theories, lemmas, certificates and strategies as interned B objects, with a portable wire
  (`engine/genesis/bwire.py`).
- **Strategy as data:** the prover's move order is a strategy object (`genesis/strategy`) instead of code.
- **Abstraction:** use sites anti-unified as B objects (`engine/genesis/abstract.py`).

## Not yet connected

- **Moves as rules:** the prover's moves as `learned_dispatch` rules rather than Python methods.
- **Learned strategy:** the strategy object learned by the existing tactic learner or `evolution.py`.
- **Questions:** taken from `terms.py`, so stage-1 missions go straight in.
- **Conditional statements:** as V116 sequents, instead of the ite encoding.
- **Candidate definitions:** from `syntax_growth.py` and `recursive_programs.py`, instead of invent.py's fixed
  shapes.
