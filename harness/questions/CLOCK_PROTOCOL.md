# Guarded process experiment

Freeze this protocol, the four search settings and grader before drawing
one 63-bit seed. Save the source fingerprint with the draw. This is a
local experiment. Run in Python 3.12 from the repository root.

```sh
python3 harness/questions/clock_compare.py --seed SEED --out scratch/new-draw.json
```

All arms receive the same anonymous guarded edits and the supplied law
F(start) minus F(end) equals price. Every arm uses the same rational fit
and complete multilinear Boolean product grammar. No affine shortcut,
solved formulas, traces or optimal labels are supplied. Score either a
formula replayed over every legal edge or a checked combination of legal
edges cancelling all state weights with nonzero combined price.

- Fixed tries products by degree and input position.
- Ranking learns a degree histogram and the sign of the association
  between edit frequency and selected bits. It reprioritizes the grammar.
- Construction also isolates states from a failed fit, constructs a
  separating product and checks lower degrees on varying coordinates.
- Shuffled runs the same construction but randomly permutes proposal bit
  positions within each degree. It falls back to remaining same-degree
  products before advancing. Verification and target costs never change.

The latter three train identically from scratch on unit-cost coins and
independent clears at 3 and 4 bits. Fixed pays no learning cost. The
training schedule is independent of test data. Freeze the resulting
priority data and reload before every test. Each arm gets 520,000 units
and 20 wall seconds per family, including generation, training, failed
attempts, checking and reloading. Divide remaining units equally between
remaining jobs at each step. Charge operations in the published meter.
Use a fresh subprocess per arm and family. The outer wall timer includes
interpreter launch, imports, computation, serialization and shutdown.
A timeout scores zero for that family. The work proxy omits interpreter
overhead. Keep elapsed time separate.

Use two relabelled cases each at 5, 6, 7 and 8 bits per family. Include
independent blocks, nonuniform prices, rooted forests with hidden affine
coordinates, adjacent swaps and deliberately inconsistent diamonds.
These generators are held out of training. Their design is known to the
developer. Use the same seed plus family index for all four arms.
The primary score is the unweighted mean of family verified fractions.
Report paired differences, incorrect certificates, abstentions, setup
and frozen cost. Retain all outcomes, coefficients, contradiction witnesses
and input digests. The seed reconstructs inputs. No sampling uncertainty
claim or tuning after this draw. Equal scores leave superiority unproven.
