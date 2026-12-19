# Step 1 harness

The 19 Dec 2026 comparison of old engines on fresh problems. Results: `../../docs/STEP1_RESULTS.md`.

- `problems.md`, `answers.py`/`answers.json`: 16 whole problems with independently computed reference answers.
- `enc_v114/`, `enc_v188/`: literal encodings, checked at small sizes by `check_enc.py`.
- `partb.py` → `partb_requests.json`, `partb_hidden.json`: 49 tasks in CP103's request kinds, with hidden grading targets.
- `run_parta.py ENGINE BUDGET` (ENGINE = `v114` or `v188`), `run_partb.py ARM...` (ARM = `fifo`, `both`, `predictive`, `full`).
- `runs/`: raw outputs, traces (`trace_cp103.json`) and the feature matrix.
- `FREEZE_*.sha256`: hashes recorded before any engine ran.

The old engines are not in this repository. Point these variables at an old-repo checkout:

```sh
export PSOLVER_OLD_REPO=/path/to/Psolverproj       # branch psolver-cp86-information
export PSOLVER_CP103=/path/to/extracted/PSolver     # unzip CP103/PSolver.zip
export PSOLVER_CP70=/path/to/cp70/full_engine       # git worktree add cp70 569d923
```
