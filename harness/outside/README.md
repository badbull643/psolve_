# Outside problems

Problems the project did not write, for tests the engine's developers did not design.

- [`minif2f.json`](minif2f.json): 58 theorems from miniF2F (github.com/openai/miniF2F, commit 4e433ff5, Lean 3
  `lean/src/test.lean` and `valid.lean`). [`minif2f.py`](minif2f.py) translated them. It keeps a theorem only when
  every binder is an integer or natural variable or a hypothesis, and everything else is polynomial arithmetic,
  remainders and divisibility by numerals, comparisons, connectives and integer quantifiers. Lean's truncated
  natural subtraction and its division are left out. 430 theorems are left out; `skipped` counts them by reason.
  24 come from the valid split and 34 from the test split. All are true.

```sh
git clone https://github.com/openai/miniF2F /tmp/minif2f
python3 harness/outside/minif2f.py /tmp/minif2f --out harness/outside/minif2f.json
```
