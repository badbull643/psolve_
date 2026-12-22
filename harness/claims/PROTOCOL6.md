# Confirmatory run: composition with a budget large enough for four variables

Written and frozen before the seed was drawn. `compare6.py` records the fingerprint.

**Why.** The [fifth comparison](RESULTS5.md) failed its first question: `compose` and `invent` both verified 20. A check made
after seeing the results found that a four-variable proof needs about 760,000 to 1,100,000 units of deep search, more than
the stage receives at 2,000,000 units per claim. At 10,000,000 units the curriculum library proved a `muir4` claim. The
cap was chosen without checking that.

**What changes.** Only the cap on the new set, from 2,000,000 to **6,000,000** units per claim, and new draws under a new
seed. The arms, curriculum, families, questions and pass rules are those of [PROTOCOL5](PROTOCOL5.md). `cold` is left out
because no question uses it.

**First launch.** Seed 3623215381760488280 crashed before printing any result: the template validator rejected moves
deeper than 8 levels, which composition produced at this budget. The limit was raised to 64 levels and 4,000 splits, and
the stored-move size is now counted without validating. The harness was frozen again and run with a new seed.

**What it can show.** The families are now exposed, and the cap was chosen after a failure. A pass would confirm that
composition helps once the budget allows it. It would not be a fresh test of new families.
