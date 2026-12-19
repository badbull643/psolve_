# Boundary

The fixed parts the engine can't change (BASELINE section 2). The engine never imports this package. In a run, the boundary for each problem is its own process (`server.py`), and the engine reaches it only through `client.py`, which holds no evaluator and no answer.

| Item | Where | What it does |
|---|---|---|
| A8 Experiment service | `session.Session.experiment` | `experiment({constant: smaller value}, max_work=N)`. At least one constant must be smaller than stated and none larger; anything else is refused at no cost. Returns the value, `too_costly` or `error`. Costs 100 units plus the work done, capped by `max_work` and by what's left of the budget |
| A2 Checker | `session.Session.submit` | Compares a submitted answer with the problem's hidden reference answer, computed independently (task generator or harness). With no reference it evaluates the stated problem if that is feasible; otherwise it replies `undecided` and the submission isn't counted |
| A3 No oracle | `session.Session.submit` | Replies `pass` or `fail` only. 3 submissions per problem by default, then `refused` |
| A4 Meter | `session.Meter`, or the engine's `residual_unified.Meter` | The server enforces the budget; `client.Boundary(meter=…)` mirrors every charge onto the engine's meter |
| A7 Log | `session.Session.log`, `verify_log` | Append-only and hash-chained: every request, reply and charge. `server.py --log` writes it out |

## Hidden evaluator

`evaluator/run_eval.py` runs V114's evaluator (`evaluator/v114/psolve/`, copied from the old repo's `versions/V114/psolve/`) in a separate process whose import path holds nothing else.

Work is counted deterministically: one unit for each domain element any binder visits, each outer object, each condition check and each step of an unbounded inner search. When the count passes the limit the evaluation stops with `too_costly`, so the same request always gives the same result and the same charge on any machine.

To make that possible, one file in the copy differs from V114: `terms.py`. Every generated binder loop goes through a single `_W()` hook, which calls `iterate()`. That's 13 added lines, with the evaluation logic unchanged. `run_eval.py` then counts inside `iterate()` and around `unbsearch.unbounded`.

## Not built yet

- **Certificates.** A claim with no reference answer whose evaluation isn't feasible (for example a maximum over unbounded integers) is `undecided`. A route where the engine submits a proof replayed by the kernel (`engine/psolve/scoped_proof.py`) is still to come.
- **Records in B.** Experiments are logged as JSON. Converting them into B objects in the engine's experience record (B8) belongs with the engine-side work.

## Use

```python
from boundary.client import Boundary
with Boundary('harness/step1/enc_v188/A01.json', budget=200_000, reference=313679521) as b:
    b.experiment({'n': 10})                 # {'status': 'done', 'value': 169, 'cost': 4088, 'paid': 4088}
    b.experiment({'gap': 1}, max_work=5000) # {'status': 'too_costly', 'cost': 5100, ...}
    b.submit(313679521)                     # {'status': 'pass', ...}
```
