# Results: arithmetic from B objects and elementary operations

Run on 2026-12-25 with `harness/bench/derive.py --arms explored,bare` on two bases, with the same prover:

| Base | `explored` | `bare` (definitions alone) | Exploration |
|---|---|---|---|
| hand-written equations (`defs.BASE`) | 16 / 20 | 0 / 20 | 96 s, 109 lemmas |
| **B objects and elementary operations** (`genesis/bkernel.py`) | **16 / 20** | **6 / 20** | 105 s, 109 lemmas |

Records: [derive_bbase.json](derive_bbase.json), [derive_equations_rerun.json](derive_equations_rerun.json). The
frozen derivation results ([RESULTS_DERIVE.md](RESULTS_DERIVE.md)) came from an older prover; both rows here use
today's, so they compare like with like.

## What the B base gives the engine

- **B objects:** the empty tuple, one more child (push), pairs, true and false. A natural is a tuple of marks, and
  the prover's Z and S are names for () and push(t, ()).
- **The kernel:** the meaning of the elementary operations, which is the only hand-given part:
  - join (combine);
  - removing one child, and the first and second of a pair (separate);
  - same, choose, not, and, or (compare).
- **Arithmetic** (add, mul, pow, sub, ≤, <, quot, mod) as B3 programs in fold form. Each is compiled mechanically
  into definitions by cases: a fold becomes structural recursion, and choose becomes if-then-else. No equation
  about numbers is written by hand.

On every small case, the programs run on marks, the compiled definitions and Python's arithmetic agree
(`tests/test_bkernel.py`). The kernel and the compiled definitions pass the checker's totality rules.

## Results

- **Exploration rebuilds the theory from B.** All 109 lemmas pass the checker. Commutativity, associativity and
  distributivity of add and mul hold robustly, and every one was proved from the compiled programs.
- **Same closed forms.** The B base proves the same 16 tasks as the hand-written base, sums of squares and cubes
  included.
- **More from definitions alone: 6 tasks against 0.** join recurses on its second argument, so its own definition
  already gives add(x, S(y)) = S(add(x, y)), which the hand-written base needed as a lemma.
- **Subtraction and order are now available.** Questions can use -, <, ≤, > and ≥; on naturals, subtraction stops
  at 0.

## What it took (changes to the prover, in both bases)

- **Lemmas about wrappers.** add is now a wrapper that always unfolds to join, so a lemma stated with add never
  fires. Exploration now states each conjecture with the definitions unfolded, but not the lemmas, before proving
  it. With the lemmas applied too, associativity turned into a trivial statement and the real lemma was never kept.
- **Rechecking.** A lemma added later can change how terms rewrite, so conjectures judged "already known" are
  rechecked at the end, robustly, and proved if they no longer follow.
- **Retiring lemmas.** The check for retiring a lemma also tries terms that sort above every symbol. Before, it
  retired join(0, x) = x, because test terms built from variables always sort before 0, but real sums hold terms
  like q1(n) that sort after it.
- **Speed.** The robust check uses fewer instances (each larger term in each place, plus one mixed assignment), and
  statements that differ only in variable names are checked once. Exploration went from 1,241 s to 94 s.

## Not done yet

- **Invention, abstraction and the stage-1 route still use the hand-written base.** On the B base, mod and quot
  unfold to the second and first of a pair-valued fold, which changes what a stuck subterm looks like. Moving them
  over needs their benchmarks rerun.
- **Lists of other things.** Sequences, strings and subsets need push with children other than marks, and
  induction on them.
