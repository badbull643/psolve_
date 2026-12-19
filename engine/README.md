# Engine

`psolve/` is CP70's complete package (94 modules, byte-identical to the old repo's `v212_self_application/strict_source/psolve` at commit `569d923`) plus CP84's nine `b_*` modules. See `../docs/PROVENANCE.md`.

Where the BASELINE items live:

| Item | Modules |
|---|---|
| B objects, identity | `base_objects`, `structural_identity`, `compositional_objects`, `finite_map` |
| Elementary instruction set | `elementary` |
| Elementary operations on B objects (V26/V77 verbs) | `operation_algebra` |
| Proof kernel | `reasoning`, `scoped_proof`, `proof_rules` |
| Meter | `residual_unified` |
| Interpreter, dispatch | `learned_dispatch`, `program_kernel` |
| Search and synthesis | `universal_discovery`, `syntax_growth`, CP66–CP70: `relational_discovery`, `collection_discovery`, `adaptive_collection`, `hypersection_discovery` |
| Library | `recursive_programs`, `program_learning`, `induce_core` |
| Tasks, recursive obligations | `task_runtime`, `worklets`, `discovery`, `dependent_build`, `typed_repair`, `proof_frontier` |
| Information, representation | `information_tasks`, `support_tasks`, `representation_tasks`, `equivalence_graph` |
| Self-application (partial) | `meta_policy`, `meta_portfolio`, `meta_economics`, `strategy_*` |
| CP84 discovery | `b_streams` (composing discoveries), `b_language` (primitive invention), `b_inquiry` (follow-ups), `b_interventions` (separating examples), `b_generations` (abstraction) |
| Problem envelope | `mission` (V185 schema), `terms` |

`entry.py` is the single entry point: `solve(boundary, budget)` turns any V185 mission into a B task (`base_engine.mission_task`, `freeze_params`), tries each route in `ROUTES` whose `accepts` list contains the task's root, submits a candidate to the checker, and reports. Routes are added, never removed. The registry order and budget rule are a declared seed policy, to become engine-rewritable (B9). The engine never imports `boundary/`; the caller (`../solve.py`) supplies the handle.

| Route | Accepts | Source |
|---|---|---|
| `cp70-hypersection` | `term/exists` (nested integer existential claims) | `hypersection_discovery.py`. Answers are `proved` (a replayed certificate) |
| `small-cases` | `term/count`, `term/total`, `term/minimum`, `term/maximum` | `small_cases.py`: small cases, described by CP84's learner (`b_streams`), checked on 2 held-back points, extrapolated. Answers are `conjecture` |

**Arms.** `solve(…, arm='strict')` is the stage 1 headline: the experiment service is off and the small-cases route computes small cases with `own_cases.py`, the engine's own counter. It turns the problem term into a B program (`prog/fold`, `prog/enumerate`) and runs it one metered step at a time, through `elementary.step` for the approved instruction set and single `problem_op` steps for operators the statement itself uses. None of V114's evaluator tricks are included. `arm='experiments'` is the labelled control, where small cases come from the boundary.

`run_cp70.py` is CP70's original standalone runner, kept for reference. It accepts `--term` or `--mission`, but only for nested integer "there exists" claims; anything else is reported as outside.
