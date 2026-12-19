# Testing rules

These three rules replace the old charter. They are what makes a result trustworthy.

1. **Freeze before testing.** Commit the engine, the task generator and the run settings, and record the commit hash, before any test problem is read or generated. Nothing is changed during a run. A fix after a run is a new version, tested on new problems.
2. **Fresh problems.** A result counts only on problems the engine and its developers have not seen. Problems used once are exposed and become regression problems from then on.
3. **Keep failures on record.** Every run's outputs are kept, including misses, wrong answers and crashes. No result is dropped to make a table look better.

## Regression gate

A new version cannot become the parent of the next one if it loses an already-solved problem, unless the loss is written down and accepted. The gate is:

- `tests/run_all.sh`: engine smoke tests and CP84's unit tests;
- `harness/step1/`: the step 1 problems, run against the old engines for comparison (see `harness/step1/README.md`).

Removal experiments (ablations) run on a branch, and always end with a restore.
