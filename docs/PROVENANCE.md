# Where everything came from

Old repository: `https://github.com/badbull643/Psolverproj`.

| Here | Source in the old repository | Check |
|---|---|---|
| `engine/psolve/` (94 modules) | Branch `psolver-v212-cp70-hypergraph-discovery`, commit `569d923`, `full_engine/psolve/` (CP70) | Byte-identical to `v212_self_application/strict_source/psolve/` at the same commit (94/94) |
| `engine/psolve/b_*.py` (9 modules) | Branch `psolver-cp86-information`, commit `80cc62b`, `CP84/full_engine/psolve/` | CP84's 18 other modules are byte-identical to CP70's; CP84's tests pass on the merged package |
| `engine/run_cp70.py`, `learned_book.json`, `seed_prior.json` | Commit `569d923`, `full_engine/` | Copied unchanged (runner renamed) |
| `tests/cp84/` | Commit `80cc62b`, `CP84/*.py` | Copied unchanged |
| `boundary/evaluator/v114/psolve/` | `versions/V114/psolve/` on branch `psolver-cp86-information` | 25 of 26 files unchanged. `terms.py` gains a 13-line counting hook (`_W`); see `boundary/README.md` |
| `harness/step1/` | Written 19 Dec 2026 for the step 1 comparison | Problem set and encodings hashed before any engine run (`FREEZE_*.sha256`) |

## Not copied, referenced only

| Engine | Old-repo location | Why it matters |
|---|---|---|
| V114 | `versions/V114/psolve/` | Step 1: 16/16. Source of the stage 2 toolkit and of the evaluator for the experiment service |
| V185 | `v185_development/psolve/` | Integrated engine that still contains V114's pipeline (inherited route) |
| V188 | `v188_development/` (run `bootstrap.py` to copy V187 base files) | Certified exact counting. Step 1: 10/16 |
| CP103 | `CP103/PSolver.zip` (the branch checkout itself fails to import `full_engine`) | Step 1 Part B comparison; CP90/CP94/CP99 self-modification tooling |
| CP83 | `CP83/full_engine/psolve/` | Original source of primitive invention and follow-ups (also in CP84) |
| V79b, V82 | `versions/V079b/code`, `versions/V082/code` | Question selection (F10) |
| V91–V95, V103 | `engines/unified_engine_V94_V95`, `engines/law_engine_V103` | Witness-directed moves (F3), naming by relation (F11) |

To run the harness against these, point the environment variables in `harness/step1/README.md` at an old-repo checkout.
