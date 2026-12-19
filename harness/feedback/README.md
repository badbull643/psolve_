# Can a change to the learner help it learn another method?

PSolver normally refits a candidate after its first failed check. This experiment lets it edit a small B program that determines how many failed checks to collect before fitting again. One acquired program controls subsequent learning in four existing mathematical methods. Neither the programs those methods fit nor the answers travel between problems.

## Reproduce

Run with Python 3.12 or later from the repository root. Use a fresh directory. The evaluation seed was drawn after development on seed 71.

```sh
python3 harness/feedback/trial.py --seed 329557450 --out scratch/feedback
python3 harness/feedback/trial.py --out scratch/feedback --verify
```

Omit the seed for a fresh draw. Verification repeats acquisition, adoption, prediction and scoring, comparing every saved file byte for byte. Keep generated records local. The training logs show proposals and internal scores. The policy files contain only a program, lineage, format and digest. Predictions include the fitted operation identifier and the decisions made after failed candidates. The results file separates operating and training costs.

The ordinary solver retains its original one-failure behaviour. The experimental controller is loaded only in this harness. The engine source fingerprint changed when the verifiers gained the shared feedback interface. To verify older records against their original fingerprint, use the corresponding earlier commit.

## What can change

[The verifier interface](../../engine/invention.py) enumerates violations lazily. A failed candidate always returns a rejection. The policy can request further failed examples from that candidate, up to the number of proof obligations. It cannot skip the first failure, approve a candidate or change a target. An accepted candidate has passed the entire original verification loop. Each later fit uses the accumulated distinct failure keys.

[The learner](learner.py) starts with the constant one. The first edit can substitute two, four, eight or a diagnostic. The four inputs are the number of obligations, checks through the first failure, previous distinct failures and the current candidate number. Edits may also add or subtract an input, one or two, double the expression or halve it with integer division. A second search extends the best first program. The resulting integer is clamped between one and the number of obligations.

Each proposed policy runs fresh fits. Minimise the number of unverified solutions, then work. Retain the original unless the training winner strictly improves that ordering on both practice and a separate adoption batch. A failed adoption or exhausted training budget restores the original. The external evaluator supplies no scores during this process. A bounded loader checks the parent, allowed edits and digest before later use.

The developer supplied the editable decision, inputs, grammar, search, adoption rule, method selection, mathematical bases, exact linear fitter and proof obligations. PSolver constructs and selects a feedback expression, then constructs new mathematical expressions under its control. The controller search itself stays fixed. All four methods share an equation fitter. Transfer here tests a change of mathematical obligations within that shared machinery.

## One paired comparison

Each training batch contains two sums and three inverse problems. Practice uses sum degrees two and three and inverse degrees two, four and six. Adoption uses sum degrees three and four and inverse degrees three, five and seven. Changing numeric parameters does not necessarily change the fit. In particular, sums of the same degree share a derivation.

Freeze and reload the policy before generating three mixed draws of 32 problems each. Every draw contains eight problems per method. Repeated inputs count as repeated uses. [The generator and independent references](problems.py) use the following checks.

| Exposure | Method learned from scratch | External check |
|---|---|---|
| Familiar | Discrete summation operator | Direct integer summation |
| Familiar | Bound for future inverse images | Enumerate positive ordered-by-size pairs and bound unseen pairs |
| Held out | Update a remaining sum after repeated symbols | Enumerate separated choices or labelled parking sequences |
| Held out | Weighted counts over coordinate partitions | Enumerate words and check original block matches or symmetry comparisons |

Compare four policies on each identical mission. The frozen learner takes one failure. A supplied alternative takes all failures. A separate learner searches only the fixed sizes one, two, four and eight. The editable learner searches the full expression language. Only the last two incur acquisition charges. Each has ten million engine units for the entire search and adoption process. Each subsequent attempt gets one million units including parsing, fitting, verification and execution. The harness selects an existing method from the term structure. It bypasses portfolio routing and fallbacks.

Report fitting work separately from full operating work. Add each acquisition once across the mixed workload. The meter measures engine operations. External grading, orchestration, logging and some Python overhead are excluded. The first question is whether learning on the held-out methods gets cheaper with no loss in checked answers. The second is whether the full mixed workload earns back the search cost. Inspect the two held-out methods separately and compare the simpler controls before recommending adoption.

## Decision

Keep the ordinary policy. The learned expression collected more evidence on later failed candidates. This reduced work most on sums. It helped some partition fits, but the sequence learner did extra checking without reducing its number of attempts. The combined held-out fits got more expensive and the mixed workload did not recover training costs. The supplied collect-all alternative was cheaper overall on this mix, yet also increased held-out costs.

This establishes that a bounded edit can change how later methods are learned. It leaves general improvement unproven. A useful next test would let the learner retain its parent when evidence of benefit is weak on a new type of problem. Keep these evaluation draws out of any future claim of fresh transfer.
