# Continuing PSolver research

Start with [the research direction](docs/RESEARCH.md) and [the framework audit](docs/FRAMEWORK_AUDIT.md). The central question is whether PSolver can extend and eventually replace its supplied methods, including the methods that improve it.

Keep the full solver, discovery experiments and the original [minimal-foundation control](docs/BASELINE.md) distinct. Preserve useful routes when running ablations. Explain which pieces a developer supplied, which the engine constructed and which it can actually change on a later problem. Separate solver gains from gains in the learning process.

The [observation experiment](docs/OBSERVATIONS.md) follows up on the audit. It distinguishes constructing a feature from improving the procedure that constructs features.

The shared entry point is `solve.py`. Run `sh tests/run_all.sh` from the repository root for the regression suite. The [framework experiments](harness/framework/README.md) are isolated comparisons and leave the default solver unchanged.
