# Boundary (not built yet)

The fixed parts the engine can't change (BASELINE section 2):

- **Checker (A2):** finite claims checked by evaluation; anything else by a certificate replayed in the proof kernel.
- **No-oracle rule (A3):** submissions to the checker are counted and limited; the reply is pass or fail only.
- **Meter (A4):** every step, evaluation, check and experiment is charged.
- **Experiment service (A8):** `experiment(problem, smaller constants)`. At least one constant must be smaller and none larger. Returns the value or "too costly". The evaluator (V114's `evaluate.py`) stays hidden from the engine and never runs on the stated problem. Every experiment is charged to the problem's budget and logged. Reports show experiment cost separately.
- **Objective (A6):** checked solutions per unit of metered work on fresh tasks, measured by the outside harness.
