# Where the working ideas went: lineage audit V114 → CP103

Claude, 19 Dec 2026. Sources: the git history of `psolver-cp86-information` and the `psolver-v212-cp70-hypergraph-discovery` branch, each checkpoint's own reports and HARDCODED/feature registers, direct comparison of source files, an import-reachability check, a runtime call trace of CP103, and three new runs (noted below). I did not unpack every split `.tar.xz` archive. Where a claim rests on a checkpoint's own report rather than on code I ran, the report is cited.

## Short answer

1. **CP103 uses B objects, but almost nothing else from the older engine.** At runtime the B arena (`base_objects`, `structural_identity`, `compositional_objects`) is the busiest code in the engine. The proof kernel is gone. From `reasoning.py`, only `encode`/`decode` run. Derivations, instantiation and substitution never run. `terms.py` (the V105 problem language), `program_kernel.py` and `finite_map.py` are shipped and loaded but never called. Elementary arithmetic lives in two separate small VMs: `add sub mul lt` in CP86's integer engine, and `+ - * % // == <` in CP85's `b_rebuild`. Both are narrower than the instruction set V210 declared.
2. **Of the 43 capabilities V212 recorded (CP19 register), only two still have their implementing modules both present and running in CP103: the B arena (B01) and object identity (R02).** B02 survives only as the proof codec. For G01, G06 and G09, CP103 ships a module (`terms`, `program_kernel`) that never runs. For the other 37, no implementing module is present (`harness/step1/runs/cp19_vs_cp103.json`). This is matched by module name. CP88–CP102 rebuilt narrower versions of a few capabilities under new names: checkpoint replay, counterfactual policy trials, and separator questions.
3. **V114 was better because it shipped a broad, human-written, general toolbox. It hadn't learned anything.** On the step 1 problems, every V114 answer came from a generic built-in: the typed term evaluator (9 problems), small-case sweeps plus recurrence fitting over "verbs" (5), unbounded dovetail search (1), and a sample-checked stop rule (1). None came from a learned library, and none used the problem-specific items V114 discloses (the K1 parity key, the O02 template atoms). You're right that the knowledge was human-supplied. But it was general tooling, and that is exactly what the project later deleted on principle.
4. **Ideas get dropped by a repeated, identifiable pattern:**
   - ablation experiments become the new baseline;
   - a new entry point is written for each checkpoint, so old routes become unreachable even while their code is still present;
   - branches fork from older commits;
   - "opt-in" positives never become defaults.

## How the engine changed

| Stage | Engine size | What it accepts | What happened |
|---|---:|---|---|
| V114 (14 Dec) | 26 files, 6,554 lines | Whole problems in the term language, including unbounded domains | Held-out S1–S4: 4/9. Step 1: 16/16 |
| V115–V176 | (V116–V162 built in a separate workspace, imported later) | Whole problems | Symbolic proof foundation (V116), proof-carrying equivalence (V121–122), certified optimisation (V175: 33→44/80), residual counting (V176: 42→55 exact) |
| V185 | 123 files, 27,495 | V185 JSON missions | Integrated engine. V114's modules are still present, mostly byte-identical, and reachable as the "inherited" route |
| V186–V188 | 136 files, 29,648 | Same | New entry points (`lazy_engine`, `synthesis_engine`) don't route to the inherited path. Step 1: 10/16 |
| V192 | | | "Universal B nucleus" introduced |
| **V205** | **17 files, 1,390** | Same | **"Wholesale legacy deletion": 369/380 → 48/380 (321 losses, 0 gains).** Published anyway, and became the base |
| V208 | 24 files, 2,506 | Same | Recovered to 248/416 with supplied specialist maths |
| **V209–V211** | 876–2,401 | Same | Zero supplied maths: 0/416. Elementary foundation: 53/416. V211 prohibits even the general finite-domain evaluator, and plans to "restore earlier knowledge as library objects once discovery is shown". That restore never happened |
| V212 CP1–CP54 | 77 files, 16,537 | Closed Boolean evaluation only | Structural recovery. CP19 records 43 capabilities |
| CP55–CP70 | (side branch, one commit) | Numeric constraint systems | CP69: 15/18 trained vs 10/18 cold. CP70: 14/16 vs 10/16. **Never merged** |
| **CP81** | 21 files, 2,663 | One-variable `F(x)=y` on [0,1000] | **Forked from CP54, skipping CP55–70.** Kept only the foundation files and `universal_discovery` |
| CP82–CP84 | up to 27 files | Integer observation sequences | CP84: 63/67 models, including partitions built from σ |
| **CP85** | **11 files, 1,149** | Integer sequences | **Deliberately removes the CP83/CP84 search engines, the proof kernel (`proof_rules`, `scoped_proof`), the mission envelope, `learned_dispatch` and `universal_discovery`** |
| CP86–CP103 | 73 files, 8,404 in total | 8 narrow request kinds | Meta-learning layers on top of CP85's VM. Step 1 Part B: 11/49 (FIFO 17/49) |

## Ideas that worked and where they are now

"Evidence" is the original checkpoint's result, plus step 1 where I tested it.

| Idea | Origin | Evidence | Status in CP103 |
|---|---|---|---|
| Typed term evaluator over all domain kinds, including unbounded dovetailing | V105–V108 | Step 1: 9 exact answers plus A11 | Absent. Not routed by V188, deleted at V205, prohibited at V211 |
| Small-case sweeps plus verb-relation recurrence fitting | V105, V110 | Step 1: all 5 problems too large to brute-force (A01, A02, A03, A07, A16) | Absent (deleted at V205) |
| Stop rule for unbounded minimum | V108 (added for held-out H1) | Step 1: A15 | Absent |
| Witness → obligation table, symmetry, CP-SAT hints and cuts | V93, V113–V114 | Supported pre-V104 (V88, V89, V93) | Absent (deleted at V205) |
| Inherited route in the integrated engine | V185 | Today's V185 run: A02 certified, plus A04, A08 and A09 as uncertified claims, all missed by V188 | Lost at V186–V188 (routing), deleted at V205 |
| Certified exact counting (residual state, lazy carriers) | V176, V187–V188 | Step 1: A01, A03, A07 and A16 certified in under 1.3 s each | Classed "excluded maths" (V209/V211); absent |
| Certified optimisation route | V175 | 33→44/80 exact | Excluded; absent |
| Scoped proof kernel, proof rules, derivations | V116–V117 | Basis of every certificate up to CP84 | Removed at CP85; CP103 keeps encode/decode only |
| Proof-carrying equivalence (e-graph) | V121–V122 | V212 register I06 | Absent since CP81 |
| Whole-problem mission envelope | V185 | | Shipped until CP84, removed at CP85 |
| Typed learned dispatch over B rules | V204–V205 | | Removed at CP85 |
| Relational, collection, adaptive and hypersection discovery | CP67–CP70 | 15/18 vs 10/18; 14/16 vs 10/16 | Never merged into the main line |
| Universal discovery | CP66 | | Kept CP81–CP84, removed at CP85 |
| Persistent sequence campaign learner | CP84 | 63/67. **Today, fresh Part B sequences: 9/12 vs CP103's 4/12** | Removed at CP85 |
| Self-chosen follow-up investigations | CP83 | 12/17 in all three orders (vs 12, 12, 9 without) | Removed with the CP83 engine at CP85 |
| FIFO integer search | CP86/CP89 | Archived 66 vs 34. Step 1: 17 vs 11 | Present, **not default** |
| Longer finite search ceiling | CP89 | 119/120 vs 112/120, 39% fewer checks | Present as an option, not default |
| Naming functions by defining relation, including inverses | V103 (law engine) | Recovered laws outside the vocabulary | Sequences only at V114; absent now |
| B arena, structural identity, portable B graph | V151, V192 | | **Present and central** |

## Why ideas keep getting dropped

1. **Removal experiments become the baseline.** V205 ("wholesale deletion", −321 problems), V209 (zero maths), V211 (no evaluator) and CP85 ("how much survives removal of CP83/CP84") were each designed as tests. Each test's stripped engine then became the parent of the next checkpoint, and there was never a restore step.
2. **A new entry point every few checkpoints:** `psolve.run` → `mission_engine` → `lazy_engine` → `synthesis_engine` → CP81 `Lab` → `psolver.py` → `full_engine.py`. Each one picks its own routes, so working code stops being called long before it is deleted. V188 still contained V114's modules and could import them, yet rejected every unbounded problem in under a millisecond.
3. **Policy changes moved the goalposts.** Certification-only scoring relabelled V114-style answers as "legacy claims". "Zero supplied maths" then classed the evaluator, exact counting and optimisation as forbidden, with restoration promised for later.
4. **Forks from older commits.** CP81 branched from CP54, so CP55–CP70 never entered the line. V116–V162 were developed in a separate workspace and only imported afterwards.
5. **Opt-in asymmetry.** Positive findings (FIFO, longer slices, CP96/97 classes) stay opt-in with "default unchanged". CP103 then integrates the opt-in learning layers, which showed no gain on new tasks.
6. **Feature registers record but don't enforce.** CP19, CP23 and CP86 track features in TSVs, but nothing fails when a module disappears or stops being reachable. FEATURE_RETENTION.md explicitly allows retirement without reintroduction.

## Recommendation

- Rebuild from V185's integrated engine. It still has V114's full pipeline, plus V188's certified counting and V176's routes.
- Add CP84's sequence learner as a route, and the B arena as the shared data format.
- Use one entry point. Routes get added, never replaced.
- Treat the step 1 harness (Part A, Part B and the CP84 sequence check) as a regression gate. A checkpoint that loses a solved problem doesn't become the parent until the loss is fixed or explicitly accepted.
- Run removal experiments on a branch, and always end them with a restore.
- The CP55–CP70 modules are worth recovering from the side branch, since they were positive and never tested in the main line.

## New runs behind this audit (files in `harness/step1/runs/`)

- `trace_cp103.json`: call counts for every file and function in CP103 on the CP88 demo plus the 49 Part B tasks.
- `cp19_vs_cp103.json`: each V212 capability's modules against CP103.
- V185 integrated engine (30 s per problem) on A02, A04, A08, A09, A11 and A15: certified answer on A02, uncertified "legacy" answers on A04, A08 and A09, unresolved on A11 and A15.
- `cp84_sequences.json`: the CP84 campaign learner on the 12 Part B sequences got 9/12. It missed 3^n−2^n, Motzkin and the primes.
