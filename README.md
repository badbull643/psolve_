# PSolver

A general mathematical problem solver built on B objects. The current goal is **stage 1**: show that the engine can solve problems with no supplied mathematical tools, and that it improves its own procedures across generations. The toolkit from earlier versions is reintroduced in stage 2.

This repository starts fresh from the useful parts of [the old project](https://github.com/badbull643/Psolverproj). Everything here is traceable to its source (`docs/PROVENANCE.md`).

## Layout

| Path | Contents |
|---|---|
| `engine/` | The engine: CP70 (the most complete B-based engine in the old archive) merged with CP84's discovery modules. 102 modules, standard library only |
| `boundary/` | Fixed parts the engine can't change: experiment service, checker, no-oracle rule, meter, hash-chained log. Runs in its own process |
| `tasks/` | Stage 1 problem generator. Spec only so far; frozen before any stage 1 run |
| `harness/step1/` | The step 1 comparison of old engines (problems, reference answers, encodings, runners, raw results) |
| `tests/` | Regression gate |
| `docs/` | Read in this order: `BASELINE.md`, `ENGINES.md`, `TESTING.md`, `STEP1_RESULTS.md`, `AUDIT.md`, `PROVENANCE.md` |

## Run

Python 3.12 or later.

```sh
./tests/run_all.sh                       # regression gate (about 50 s)
cd engine && PYTHONPATH=. python3 run_cp70.py   # CP70 demo: certified answer with a replayed proof
```

## Where things stand

- **Done:**
  - The engine is assembled and passes the gate. CP84's learner gets 9/12 on fresh sequences, where CP103 got 4/12.
  - The boundary is built (`boundary/README.md`).
- **Next (`docs/ENGINES.md`, build plan steps 3–7):**
  1. Widen the entry point to whole problems (it currently takes only nested integer "there exists" claims).
  2. Write and freeze the task generator.
  3. Port V114's small-case and time-sharing strategies as B programs.
  4. Make the scheduler, scoring and adoption rule rewritable B programs (B9). This is the main research step.
