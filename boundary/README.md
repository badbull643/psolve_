# Boundary

The fixed parts the engine can't change (BASELINE section 2). The engine never imports this package. In a run, the boundary for each problem is its own process (`server.py`), and the engine reaches it only through `client.py`, which holds no evaluator and no answer.

| Item | Where | What it does |
|---|---|---|
| A8 Experiment service | `session.Session.experiment` | `experiment({constant: smaller value}, max_work=N)`. At least one constant must be smaller than stated and none larger; anything else is refused at no cost. Returns the value, `too_costly` or `error`. Costs 100 units plus the work done, capped by `max_work` and by what's left of the budget |
| A2 Checker | `session.Session.submit` | Compares a submitted answer with the problem's hidden reference answer, computed independently (task generator or harness). With no reference it tries a supplied certificate, then evaluates the stated problem if that is feasible; otherwise it replies `undecided` and the submission isn't counted |
| A3 No oracle | `session.Session.submit` | Replies `pass` or `fail`, plus `basis: certificate` when a certificate settled the value. 3 submissions per problem by default, then `refused` |
| A4 Meter | `session.Meter`, or the engine's `residual_unified.Meter` | The server enforces the budget; `client.Boundary(meter=…)` mirrors every charge onto the engine's meter |
| A7 Log | `session.Session.log`, `verify_log` | Append-only and hash-chained: every request, reply and charge. `server.py --log` writes it out |

## Hidden evaluator

`evaluator/run_eval.py` runs V114's evaluator (`evaluator/v114/psolve/`, copied from the old repo's `versions/V114/psolve/`) in a separate process whose import path holds nothing else.

Work is counted deterministically: one unit for each domain element any binder visits, each outer object, each condition check and each step of an unbounded inner search. When the count passes the limit the evaluation stops with `too_costly`, so the same request always gives the same result and the same charge on any machine.

To make that possible, one file in the copy differs from V114: `terms.py`. Every generated binder loop goes through a single `_W()` hook, which calls `iterate()`. That's 13 added lines, with the evaluation logic unchanged. `evaluate.py` differs in one line: progress messages no longer copy every value found so far. `run_eval.py` then counts inside `iterate()` and around `unbsearch.unbounded`.

## Certificates

`submit(answer, certificate)` lets a claim be graded when nobody has the answer and enumeration is infeasible. Two kinds are accepted. [`certificate.py`](certificate.py) checks `integer_cover/v1`, a flat preorder list of cuts and strides that splits one integer interval. The certificate holds no cells, values or answer. The boundary reads the original problem text, rebuilds each cell and derives the value with its own arithmetic. It shares no code with the engine, so a bad certificate can be rejected but cannot change the value.

- A hidden reference always takes precedence. A rejected certificate falls back to evaluation, and the reply names the reason in `certificate_rejected`.
- A pass on this basis is reported with `evidence_kind: certified`. It counts as solved, so the worker keeps the method it learned.
- `integer_cover/v1`: `count`, `total`, `minimum`, `maximum`, `exists` and `forall` over one finite integer interval, with integer polynomials, comparisons, `and`/`or`/`not`, `if_`, `abs`, constant powers, `%` and `//`. Nested folds are rejected, including inner counts the engine can project. Those answers stay `undecided`.
- `box_cover/v1` ([`box.py`](box.py)): a chain of up to four `forall`, or up to four `exists`, over integer ranges. Either end of a range can be `None` or depend on earlier variables. Finitely many cells cover an infinite range. Splits are cuts, residue classes and orderings of two coordinates. A comparison is settled over a cell by bounding terms, by an exact sum of squares for quadratics, or by a common divisor that rules out equality. An explicit counterexample or witness settles the claim alone.
- Outside `box_cover/v1`: mixed quantifiers such as `forall` then `exists` and variable exponents. Inequalities of degree three or more are settled only when the splits make every coefficient of one sign.
- The checking work is bounded but is not charged to the engine's meter, like the other grading work.

`python3 -m unittest -v tests.test_certificate tests.test_box` compares both checkers with enumeration on random problems and on corrupted certificates.

## Not built yet

- **Other certificates.** Unbounded counts and extrema, nested sums, mixed quantifiers, sequences, subsets and existential proofs (`engine/psolve/scoped_proof.py`) have no certificate yet. Without a reference or a feasible evaluation they remain `undecided`.
- **Records in B.** Experiments are logged as JSON. Converting them into B objects in the engine's experience record (B8) belongs with the engine-side work.

## Use

```python
from boundary.client import Boundary
with Boundary('harness/step1/enc_v188/A01.json', budget=200_000, reference=313679521) as b:
    b.experiment({'n': 10})                 # {'status': 'done', 'value': 169, 'cost': 4088, 'paid': 4088}
    b.experiment({'gap': 1}, max_work=5000) # {'status': 'too_costly', 'cost': 5100, ...}
    b.submit(313679521)                     # {'status': 'pass', ...}
```
