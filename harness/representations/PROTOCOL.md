# Can the solver construct a useful counting representation?

Freeze the engine, generator, references and scoring procedure together before choosing a salt. All templates are disclosed. This experiment tests a designed representation family. It does not measure blind discovery of an unfamiliar family.

## Comparison

Run all five conditions on the same missions from the frozen adapted state in the invention harness. Each gets 1,000,000 metered units per mission, zero submissions, no experiments and no reference. Use a fresh library per mission except where specified.

| Condition | After the existing discovery routes fail |
|---|---|
| off | Stop adding methods. Keep the earlier solver and its usual fallbacks. |
| average | Try the uniform average of counts fixed by each group element. Require the same identity checks as for search. |
| single | Fit coefficients on the identity and original equality tests only. |
| search | Allow further joins of equality tests in response to a failed fit. |
| carried | Run search with a saved library from one ungraded practice problem. Reset to this same library before every mission. |

The practice case asks for exactly one equal adjacent pair among the first four length-two blocks of a length-16 binary sequence. Charge this separately. Recheck every proposed recipe on the new problem.

## Questions and scoring

Keep the twelve exposed invention missions separate from the generated set. The necklace mission informed the design. Draw four instances each of weak and strict comparisons under rotations and reflections, strict comparisons under grid translations, and prescribed numbers of matching adjacent blocks. The first three groups have a fixed weight per instance. The last varies domain, alphabet, length and required match count. Keep every draw, including failures.

Store all predictions before importing the reference functions. Grade the first candidate, if any. Report correct, wrong and abstaining separately. For generated cases, enumerate the original objects directly, restricting to the requested weight where applicable. For exposed tasks use the existing independent references. Compare the number correct for search against each control. Count extensions and checked reuse separately. To assess reuse, compare first-route costs for carried and search, including the extra practice cost in a cumulative comparison. Full report costs include later fallbacks because submission is disabled.

The audit recomputes grades, checks ledgers, replays the arithmetic of each successful representation and checks the recorded witnesses against the recorded equations. This last check assumes the finite system and quotient counts. Enumeration tests the final answer independently. Local file hashes detect changes relative to the saved manifest, with no claim of tamper-proof isolation.

## Reproduce

Run from the repository root with Python 3.12 or later and a new output directory.

```sh
python3 harness/representations/run_trial_partitions.py --out scratch/partitions
python3 harness/representations/run_trial_partitions.py --out scratch/partitions --verify
```

The first command prints the salt and saves it in the run metadata. Supply the same value with `--salt` and another new output directory to repeat a draw. Omit it for a fresh draw. Keep local outputs outside version control.
