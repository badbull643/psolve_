# Eighth comparison: a menu the engine pruned itself

Frozen before the seed was drawn. The harness fingerprint covers this file, `compare8.py`, the menu module, the
seventh comparison's harness and everything it covers, and `compare5.py`.

## Question

The [seventh comparison](RESULTS7.md) showed, in an exploratory follow-up, that removing two supplied primitive steps by
hand gained claims. Can the engine find such removals itself, and do they hold on claims it never practised on?

## The engine's step

[`claim_menu.prune`](../../engine/claim_menu.py) runs the default deep engine on its practice claims with the full
supplied menu. It then tries leaving out one more of the 21 switchable pieces at a time, least used first. A removal is
kept only if every practice claim proved before is still proved, and the trial either proves more claims or spends
less work. A claim counts as proved when the boundary accepts its certificate. No answer key is used. All trial work is
recorded as setup cost.

## Sets, drawn with the seed

- **Practice:** 2 claims from each of the 28 families of comparisons 1 to 4 (56), at 200,000 units.
- **New:** 4 claims from each of 8 families written for this comparison and not run through the engine before
  the freeze (32): `schur3`, `powermean`, `quad4`, `quad3`, `divab`, `forms2`, `cubesum`, `false2`. Their verdicts
  were checked by brute force on small ranges. At 200,000 units, and again at 50,000 units (**tight**).
- **Familiar:** 2 further claims from each of the 28 practice families, disjoint from practice (56), at 200,000.
- **Four:** 2 claims from each of the six four-variable families of comparison 5 (12), at 2,000,000 units.

## Arms

All arms use the default deep engine without a library, on every set.

- **supplied:** the full menu;
- **self-pruned:** the menu returned by `prune`;
- **hand-pruned:** without the cut-at-1 and stride-by-2 primitives, the removal found by hand in the seventh comparison;
- **random 1 to 3:** as many pieces removed as `prune` removed, chosen at random from the 21 with the seed. If `prune`
  removes nothing, there are no random arms.

Every certificate goes to `boundary.certificate.prove`, and every verdict is compared with the known answer.

## Pilot

A pilot with seed 11 ran every arm once, on other draws from these families. All three sensible menus proved all 32
new claims at 200,000 units, so a comparison of counts there could not pass. Before the freeze the tight part was added
and question 1 changed to use it, and question 4 was added. The new families are therefore exposed to the pilot,
though not to these draws.

## Questions

1. Does the self-pruned menu prove at least as many new claims as the supplied menu at 200,000 units, and more at
   50,000?
2. Does it prove more new claims at 200,000 than the mean of the random removals?
3. Does it prove at least as many four-variable claims as the supplied menu?
4. Does it spend less work than the supplied menu on the new claims at 200,000?

The familiar set, the hand-pruned arm and the work figures are reported without a pass mark. Any wrong verdict or
rejected certificate is a bug to report.

The report also gives the setup work of `prune` and the number of claims at which its savings would repay it.

If questions 1 and 3 pass, the hub may store a pruned menu (`state['claims']['menu']`), which `claims.attempt` already
reads. The default study does not yet run `prune`.
