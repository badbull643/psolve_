# Continuing PSolver research

Start with [the research direction](docs/RESEARCH.md) and [the framework audit](docs/FRAMEWORK_AUDIT.md). The central question is whether PSolver can extend and eventually replace its supplied methods, including the methods that improve it.

Keep the full solver, discovery experiments and the original [minimal-foundation control](docs/BASELINE.md) distinct. Preserve useful routes when running ablations. Explain which pieces a developer supplied, which the engine constructed and which it can actually change on a later problem. Separate solver gains from gains in the learning process.

The [observation experiment](docs/OBSERVATIONS.md) follows up on the audit. The [probing experiment](docs/PROBING.md) then tests changes to the procedure that challenges new features. Track the cost of training the controller separately from the cost of using it.

Start integrated work with [PSolver V2](docs/V2.md) and retain [V1](docs/V1.md) as a control. Track the difference between a nominated definition, an independently checked promotion and a subsequent use on new B objects. Use the live worker, memory-only control and frozen control on the same problems. Include rejected research and restart costs in comparisons. Inspect actual failure records before adding another isolated experiment. Preserve the original baseline separately.

The latest handoff is [V2's next research direction](docs/V2.md#next-research-direction-learn-how-to-abstract). Keep supplied abstraction as starting knowledge and a control, then make abstraction and subtask formation themselves learnable. Reuse named discoveries alongside inherited operations on new B objects, including within the learner. Demonstrate an acquired change and later verified use; retain the independent grading boundary. Qwen work is parked until GPU access returns. Continue the integrated CPU engine rather than accumulating new numbered checkpoints.

The shared entry point is `solve.py`. Run `sh tests/run_all.sh` from the repository root for the regression suite. The [framework experiments](harness/framework/README.md) are isolated comparisons and leave the default solver unchanged.
