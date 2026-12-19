# Learning a policy for checking new rules

The [observation experiment](OBSERVATIONS.md) showed why testing a rule on a variation of the practice problem can be useful. It left a policy decision with the developer. Should the learner spend more work checking this rule? If so, which variation should it try first?

The [experiment](../harness/probing/README.md) makes those decisions editable and evaluates their consequences on later learning problems. It saves a **policy** for the learner. Running that policy on another finite problem produces a separate **observation** for the solver. The two files have different jobs and different checks.

## Follow the decision

1. A first fit produces a candidate observation and a search record. The controller sees the record and limited information about the syntax of the candidate. It gets no test grades.
2. A gate decides whether to challenge the fit. For example, the controller can compare the operation that measures each row with the one combining measurements across rows. Matching names are evidence about the shape of a program. They cannot prove that it is safe.
3. The controller chooses an edit pool, score and probe allowance. A score can use structural properties of a replacement. The disagreement strategy instead compares nearby rules that made the same practice decisions and seeks an edit that makes their predictions diverge.
4. The existing read checker tests edits in that order. A premature deletion triggers a refit on the enlarged practice set. Stopping early never bypasses the independent preflight on a later task.

[The controller](../harness/probing/controller.py) constructs these choices from a finite language. [The trainer](../harness/probing/trial.py) compares the resulting policies on the same starts, replays finalists on a second batch and retains the incumbent unless both comparisons improve. Selection can favour a simpler change to the gate alone. The original fixed strategy remains available for rollback.

## How to interpret the comparison

A policy that reduces the number of checks may still cost more if choosing the checks is expensive. Compare the work of generating and ranking alternatives, the work of probes and refits, and the separate cost of learning the policy. Check transitions in both directions. Two policies with the same aggregate refusal count can fail on different starts.

Use the controls to localise a gain. Forcing every rule to be challenged measures the effect of the gate. Restoring input order or the original pool tests which edits were chosen. Holding the original eight checks and learning only the gate isolates the simpler change. Replaying the frozen controller with reversed rows tests sensitivity to ordering.

The engine chooses among supplied operations and composes a decision procedure that affects subsequent fits. The developer supplied the grammar, diagnostics, rival generator, transfer critic, search and adoption criterion. The evaluation concerns rule learning inside the read-scheduling problem. A broader claim about recursive self-improvement needs evidence that the process for producing better controllers itself improved. The default solver, independent verification and original Stage 1 criteria remain unchanged.

## Decision on excess storage

The [paired follow-up](../harness/efficiency/README.md) holds the controller fixed and adds a developer-written check for values kept past their last use. It helps the learner recover from conservative fits and reduces budget failures on later problems. The supplied direct methods still cover more cases and cost less even when policy training and fitting are excluded.

**Keep the direct methods and park this line of tuning.** There is little reason to chase every remaining schedule failure while a cheaper method already handles the task. Reopen it if a new application lacks that direct method or if the engine itself proposes a materially different learning procedure.

The next useful test is whether PSolver can propose and adopt a change to how it learns, then use that change to learn a different kind of method. Compare against a frozen copy with the same starting knowledge on a mixed batch. Charge the search and keep independent answer checks. Adding another developer-written signal would test the value of that signal again.
