# Stage 1 tasks

- `generator.py`: the frozen task generator. Five families, each task a literal mission with a hidden reference answer computed by independent code.
- `PROTOCOL.md`: the rules. Families and sizes, seeds drawn at run time, budget, batches, the held-out family, and what a generation is.
- `FROZEN.sha256`: the generator's hash. The generation runner refuses to run if it doesn't match.

Run a generation with `python3 harness/stage1/run_generation.py --generation G`. Results go to `harness/stage1/runs/`.
