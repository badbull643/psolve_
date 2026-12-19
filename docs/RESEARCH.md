# Research direction

**Give PSolver useful starting knowledge. Measure whether it can go beyond what we supplied.** The long-term goal is an engine that can inspect its methods, construct alternatives, verify them and improve the process that produced them.

A rich starting library is compatible with recursive self-improvement. An engine could begin with substantial mathematics and later invent a more effective way to learn. An engine that derives arithmetic from elementary instructions might still use the same fixed learning procedure forever. These are different research questions.

## Integrated engine

[PSolver V2](V2.md) links checked subtasks, abstraction, naming, promotion and composition to the existing persistent worker. A useful discovery should be available as an inspectable operation on later B objects. Measure the cost of invoking it, whether a later construction actually calls it and how it fares against a flat definition. Keep distinct the evidence for a reusable pattern, the mathematical obligation checked on every application and the cost of improving the learner itself.

The immediate next direction is to let PSolver change **how it abstracts, forms subtasks and names discoveries**. V2 still supplies those procedures in Python. Keep their working implementations as seeds, and make their alternatives executable in B and learnable through the integrated worker. The recovered archive's naming and task concepts motivate a growing vocabulary of operations usable on new B objects, including by the learner itself. See [the V2 next research direction](V2.md#next-research-direction-learn-how-to-abstract). Prefer a substantive integrated capability to another chain of numbered checkpoints.

[PSolver V1](V1.md) puts discovery, persistent memory, policy search and rollback in the same operating loop. Treat its checked jobs as the starting point for further investigation. The cost of unsuccessful searches and sensitivity to problem order are currently visible limits. The earlier experiments below explain how the components were chosen.

[Recursive mode](RECURSIVE.md) now lets an adopted B program generate new learning rules and its own successors. The same engine can hold the program fixed for comparison. Track whether a successor ran, whether it learned better on fresh tasks and whether the change repaid its acquisition cost. In the first draw the later program could also be reached directly from the seed. A longer lineage alone gives no evidence of compounding improvement.

[Selective search](RECURSIVE.md#choosing-how-much-to-investigate) adds a second control. Keep the same generator, cheap search options and horizon forecast, then freeze only the estimates of their returns. The first comparison attributed most of the savings over recursive mode to those supplied options. Updating estimates avoided additional rejected searches under a long horizon. Short queues could miss a useful change. Evaluate the final learner on fresh fits as well as counting work spent today.

[Revisit mode](RECURSIVE.md#reconsidering-a-skipped-search) can reopen a method on new evidence after its estimated returns have fallen. Compare adaptive waits with both a fixed retry interval and leaving retries disabled. Separate an additional adoption from a net benefit. A replacement can pass two learning tests and still never recover the cost of finding it.

The [editable controller](CONTROLLER.md) now lets the active generator rewrite two decisions about its own research. A replacement can change which searches run and when earlier failures are reconsidered. Compare full bills and later learning opportunities with the same controller held fixed. The evidence used for replacement is asymmetric. Seeing an unsuccessful search gives the worker evidence for skipping it, while a skip leaves the value of the untried search unknown.

[Delayed feedback](VALUE.md) now tests skipped searches in isolation and follows acquired changes through later research. A replacement can cost more to find, make future searches dearer and still produce cheaper rules. Count how often the rule actually runs. Keep the cost of measuring an opportunity separate from its estimated return, then charge both to the experiment. Compare workers with identical training before drawing conclusions about reuse. The four-pair window, sampling rule and return calculation remain supplied research choices.

The [sustained study](SUSTAIN.md) follows that question over longer queues. One worker recovered its measurement cost against the controller on one queue. The gain did not generalize, and solving work matched memory alone. Check which stored methods were tried and actually reused. Learning when to consult memory is a promising target because an unsuccessful recall can add work on every subsequent job.

## Three questions to keep separate

| Question | What would count as progress? |
|---|---|
| How capable is the full solver? | More independently checked answers at comparable cost and error rate. Keep useful methods available. |
| Can the engine extend its starting knowledge? | An engine-constructed method survives independent checks and transfers. Stronger evidence comes when it helps construct a different method. |
| Can the engine improve how it learns? | An engine-authored change to the improvement process makes subsequent learning better than a frozen version on fresh, paired problems. Account for training costs and errors. |

The original **minimal-foundation experiment** asks how much can arise from elementary operations. Preserve its [starting restrictions and pass criteria](BASELINE.md) as a separate control. Its restrictions apply when making that claim. Giving the full solver a mathematical library does not invalidate the control. Calling a run `strict` only describes access to the experiment service.

## Evidence on changing the learner

The [feedback experiment](../harness/feedback/README.md) tests one editable decision shared by four mathematical methods. PSolver can construct and install an expression that changes how later fits respond to failure. It still relies on a supplied search over those expressions. The mixed workload benefited during execution, but the held-out methods together cost more and training did not pay for itself.

Keep these outcomes separate. A large gain on an expensive familiar problem can conceal a loss on a different method. Check transfer by method and charge for acquiring the proposed change. Retain the original learner for routine use.

## Choosing where to spend improvement work

In the [target selection experiment](../harness/targets/README.md), PSolver measured work across four methods and chose two places to investigate. It selected different interventions for different workloads, both in summation. The developer still supplied the editable mechanisms and the rule for ranking costs. The engine made its choice within those limits.

Keep the default learner. Both adopted changes reduced operating work, but only one search recovered its cost. A cheap validation win can take many more uses to repay than the workload contains. The next question is whether the engine can decide when to **skip an investigation** before spending most of its budget. Compare that decision with doing nothing and with the best simple strategy available in advance. Keep the existing evaluation examples out of any fresh test.

## What belongs where

1. **Fixed foundations for a comparison.** Keep problem meanings, external grading, hidden answers, submission limits, resource accounting and evaluation procedures outside the engine's control. The engine can propose proofs and new internal checks. Independent acceptance remains external.
2. **Supplied starting knowledge.** Declare algorithms, representations, features, grammars, search priorities, routing logic, verifiers and any inherited libraries. An earlier engine's discovery is inherited knowledge for a new run. Gradually make these components available for inspection, composition, modification and replacement. Keep working implementations available for comparison and rollback.
3. **Acquired knowledge.** Identify the actual expression, procedure, proof or policy the engine constructed during the run. Record its origin, dependencies, validation, uses and cost. A developer improvement inspired by a failed run becomes supplied knowledge for the next run.

A B object is a representation. To claim self-modification, show how a running proposer can read that object, express an alternative, test it, adopt it and use it later. There can be a large gap between serialising a program and being able to improve it.

## How to investigate a supplied component

Ask four questions before deciding whether to remove it.

- **Necessity.** What breaks when it is withheld? Can simpler operations reconstruct its effect under the same budget? Separate missing information, a limited language, search cost and failed verification.
- **Access.** Which inputs, definition, dependencies and counterexamples are actually visible to the engine? Look for useful mathematics already embedded in the features or expected outputs of a verifier.
- **Replacement.** Which alternative programs can the current engine propose and install? Compare the incumbent, a direct supplied alternative and the engine's version. Include unsuccessful searches and keep a parent state for rollback.
- **Generality.** Freeze the acquired method. Change structure, domain or representation, then check whether it helps without refitting. Compare against an equally informed control and charge for practice.

A failure in one grammar establishes a limit of that grammar on the tested inputs. Stronger claims need a reason, such as two situations that look identical to the available inputs but require different decisions.

## Keep the project cumulative

Use the common solver entry point for deployed capabilities. Keep experimental interventions in the harness until their value is established. A comparison with a feature switched off is a control. Preserve the working route. Prefer a reproducible experiment and a short explanation of what changed over another numbered checkpoint. Record negative results and leave the next discriminating question visible.

Start with the [current framework audit](FRAMEWORK_AUDIT.md). The [archive audit](AUDIT.md) explains how earlier experiments lost useful capabilities. The [baseline](BASELINE.md) remains the reference for the original Stage 1 claim.
