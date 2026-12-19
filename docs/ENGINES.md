# Which engine to build stage 1 on

Claude, 19 Dec 2026. Each candidate engine was checked against the 34 items in BASELINE.md by module and defining symbol (`harness/step1/feature_matrix.py`, results in `harness/step1/runs/feature_matrix.json`). The top candidates were then run. This is a presence check, not proof that each feature works well; the evidence column in BASELINE.md says what each feature achieved.

## Coverage of the baseline (out of 34)

| Engine | Items | Runs? | Verdict |
|---|---:|---|---|
| **CP70** (side branch, 94 files, 21.4k lines) | **27** | Yes: demo certified, proof replayed | **Base.** V212 plus the CP55–70 discovery modules |
| V212 CP54 (77 files) | 26 | Source only on this branch | CP70's canonical source. Use CP70, which is the newer snapshot of it |
| V185 / V188 | 19 | Yes (step 1: V188 10/16, V185 more via inherited route) | Not B-native. Donor for V114 features and the stage 2 toolkit |
| CP84 (27 files) | 16 | Yes: 7/7 tests; fresh sequences 9/12 | **Donor:** the only source of F14–F16 |
| V114 | 14 | Yes (step 1: 16/16) | No B objects, meter or kernel. Reference, and stage 2 toolkit |
| V211 | 13 | – | A subset of V212 |
| CP103 | 12 | Yes (Part B: 11/49) | Donor for B8–B10 tooling only |
| V210 / V205 / CP85 | 5–6 | – | Too stripped |

## What each engine lacks

- **CP70.** Missing: witness-directed moves (F3), small cases (F8), separating examples (F9), primitive invention (F14), composing discoveries (F15), self-chosen follow-ups (F16), time sharing (F17), the no-oracle rule (A3). Its entry point accepts only nested integer "there exists" claims: all 16 step 1 problems came back "outside". Self-reference (B9) is partial: `meta_policy.py` runs forked trials, but its search and acceptance contract is supplied and fixed.
- **CP84.** No obligation machinery, information analysis, return obligations, equivalence or self-modification. Input is integer sequences only.
- **V185/V188.** No B nucleus, elementary instruction set, provenance, self-reference or experience record.
- **Every engine.** No no-oracle rule (A3). No complete self-reference, where the scheduler, scoring and adoption rule are all rewritable B programs (V212's own register lists this as S07, "no general compositional recursive optimiser"). No root envelope that is both broad and B-native (V212's register: B02 and B10 partial).

## Why CP70

1. **It has your elementary operations as B objects.** `operation_algebra.py` is the V26/V77 structural verbs "reified as ordinary checked B services". No other engine has this (BASELINE B3).
2. **It has the most of the boundary and foundations:** B nucleus, the elementary instruction set (`elementary.py`), proof kernel, meter, provenance, library, task runtime with recursive obligations, and forked self-trials.
3. **It has discovery machinery no other engine has:** return obligations and bridges, information and representation tasks, proof mining, proof-carrying equivalence, and the CP66–CP70 synthesis modules (14/16 trained vs 10/16 cold).
4. **CP84 merges into it cleanly.** All 18 shared files are byte-identical. With CP84's 9 `b_*` modules copied in, CP84's tests pass on the combined 103-module package.

## Build plan

1. **Bring CP70 onto the main line.** Branch from the CP70 commit (`569d923`), not from CP103.
2. **Merge CP84's modules** (`b_streams`, `b_language`, `b_inquiry`, `b_interventions`, `b_generations`, `b_relations`, `b_composition`, `b_laboratory`, `b_campaign`). Already shown to work. This adds F9, F12, F14, F15 and F16.
3. **Widen the entry point** to the full V185 mission schema (BASELINE A1), so whole problems go in. Problem kinds the engine can't yet solve return "unsolved", not "outside".
4. **Add the no-oracle rule** (A3) to the checker interface.
5. **Port the V114 seed strategies** (small cases F8, witness-directed moves F3, time sharing F17) from V185/V188 as B programs. Their evaluation calls must go through engine-built programs, not V114's evaluator.
6. **Close B9.** Turn `meta_policy`'s fixed search and acceptance contract, plus the scheduler and scoring, into B programs the engine can rewrite. CP90's self-editing editor and CP99's paired trials with rollback (from CP103) are the nearest existing code. This is the main research step.
7. **Gate every step** with the step 1 harness, plus CP70's and CP84's own checks, so nothing that already works is lost.

Keep V114, V185 and V188 frozen and runnable alongside, as the stage 2 toolkit source and as the comparison baseline.
