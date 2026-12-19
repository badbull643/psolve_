# Stage 1 task generator (not built yet)

Written and frozen before any stage 1 run (`../docs/TESTING.md`). Families:

1. Count subsets of {1..n} with a property P (random n, random P built from the instruction set).
2. Smallest n such that a random condition holds.
3. Continue a sequence from a random recurrence.
4. Rebuild an operation (for example `%` or `//`) from the instruction set.
5. Held back: one family, chosen and frozen at the same time, used only in the final test.

Each generation draws a new random seed. Same per-problem budget in every generation.
