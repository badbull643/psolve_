# Fourteenth comparison: supplied pieces rebuilt from a generic elementary language

Seed 3387771969963104861, drawn after the engine and [protocol](PROTOCOL14.md) were frozen at
`b6efc9e333e3879ae9509576ccf571420da966828889b8a9d2fb6e591cd0645e`. [Full receipts](results/fourteenth.json).
Two earlier frozen runs produced no result (a crash, then a stalled arm); the protocol records both and what changed.

```sh
python3 harness/claims/compare14.py --seed 3387771969963104861 --out scratch/fourteenth.json
```

**Both pieces were rebuilt from a language that names neither.** For termwise, every method found the 4-node test
"every coefficient is positive", which proves as many claims as the engine's copy (93 against 93; 66 without it). For
gcd, the conjunction learner found the gcd argument itself in 2 of 3 runs. It wins back only 5 of the 14 claims lost,
because trying every k costs about 14 times more per use than the copy is charged. The exploratory follow-up below shows
that cost, not the test, is the limit.

## What the engine asked and learned from

| Piece | Practice questions to the boundary | Answered yes | Practice work |
| --- | ---: | ---: | ---: |
| termwise | 10,896 | 891 | 4.46M |
| gcd | 1,186 | 795 | 5.16M |

## Results on 108 test claims

The supplied engine proved 93. No verdict was wrong. Medians are over the 3 search seeds.

| Piece | Arm | Found a test | Proved (each seed) | Median | Rejected | Test-time yes covered | Wrong yes | Search work (median) | Program size |
| --- | --- | ---: | --- | ---: | ---: | --- | ---: | ---: | --- |
| termwise | removed | | 66 | 66 | 0 | | | | |
| termwise | asking every time | | 88 | 88 | 0 | | | | |
| termwise | enumerate | 3/3 | 93, 93, 93 | 93 | 0 | 1,041 ×3 | 0 | 1.7·10⁸ | 4, 4, 4 |
| termwise | bottom-up | 3/3 | 93, 93, 93 | 93 | 0 | 1,041 ×3 | 0 | 4.5·10⁸ | 4, 4, 4 |
| termwise | guided | 3/3 | 91, 93, 91 | 91 | 0 | 1,043; 1,041; 1,043 | 0 | 2.0·10¹⁰ | 4, 4, 4 |
| termwise | guided + made | 3/3 | 91, 93, 93 | 93 | 0 | 1,043; 1,041; 1,041 | 0 | 2.0·10¹⁰ | 4, 4, 4 |
| termwise | levels + made | 1/3 | 66, 91, 66 | 66 | 0 | 0; 1,043; 0 | 0 | 8.0·10⁹ | –, 4, – |
| termwise | shuffled control | 0/1 | 66 | | 0 | | | | |
| gcd | removed | | 79 | 79 | 0 | | | | |
| gcd | asking every time | | 90 | 90 | 0 | | | | |
| gcd | enumerate | 1/3 | 79, 79, 79 | 79 | 0 | 0; 38; 0 | 0 | 7.4·10⁶ | –, 4, – |
| gcd | bottom-up | 3/3 | 79, 79, 79 | 79 | 0 | 188 ×3 | 0 | 4.9·10⁸ | 6, 6, 6 |
| gcd | guided | 3/3 | 87, 88, 89 | 88 | **3** | 1,664; 1,491; 1,668 | **50** | 2.0·10¹⁰ | 35, 21, 32 |
| gcd | guided + made | 3/3 | 79, 79, 79 | 79 | 0 | 28; 53; 11 | 8 | 2.0·10¹⁰ | 39, 27, 39 |
| gcd | levels + made | 2/3 | 84, 84, 79 | 84 | 0 | 1,672; 1,672; 0 | 0 | 2.9·10⁹ | 18, 22, – |
| gcd | shuffled control | 0/1 | 79 | | 0 | | | | |

The engine's copies covered 1,105 termwise yes answers and 1,647 gcd yes answers on the same test-time questions,
with no wrong yes. The boundary's "never zero" answers include cases its sign argument settles, which the engine's
remaining tools already reach, so gcd coverage counts more than the gcd argument alone.

## What was recovered

- **termwise:** `lt(0, fmin_T(c))`, `all_T(lt(0, c))` or `all_T(le(0, c))`: every coefficient is positive (or
  nonnegative). On these claims, the cells the copy settles and this test misses never decide a claim.
- **gcd** (levels + made, two seeds, the same test in two orders):
  `any_K(and(all_KT(eq(mod(c, k), 0) where lt(0, sum_A(e))), any_KT(lt(0, mod(c, k)))))`. For some k from 2 to 31,
  every non-constant coefficient is divisible by k and some coefficient is not. That is the gcd argument for every gcd
  below 32, and it also settles nonzero constants, which the copy does not.
- **gcd, guided on the answers alone:** 21 to 35 nodes of nested folds exploiting coincidences in the practice
  answers. One seed's test made 50 wrong yes answers at test time, and three certificates were rejected.

## Verdicts by the rules of the protocol

1. **Recovery: yes for termwise, no for gcd.** Termwise needed 86.25 (66 + ¾ of 27); every method except levels + made
   reached a median of at least 91, and enumerate, bottom-up and guided + made reached 93. Gcd needed 89.5 (79 + ¾ of 14); the best median was 88 (guided), and the method that
   rebuilt the argument reached 84.
2. **Soundness: yes.** No certificate was rejected in the arms of methods 4 and 5.
3. **Cost of soundness: yes.** Method 4 made 8 wrong yes answers on test-time questions against 50 for method 3.
   Method 4's gcd tests were weak, though (11 to 53 yes covered), so this mostly reflects how little they say.
4. **Efficiency: yes, narrowly.** For gcd, the median test-time coverage of method 5 (1,672) exceeds the medians of methods 1 to 4
   (at most 1,664). It also used 2.9·10⁹ units against 2·10¹⁰ for guided search.
5. **Control: yes.** Each real method-5 program proved at least as many claims as the shuffled control, which found no
   test for either piece.

## Exploratory follow-up: is the gcd test held back by its cost?

Written after reading the result above, on the same test claims. [Receipts](results/fourteenth_followup.json), from
[`followup14.py`](followup14.py).

| gcd test | Charge per use | Proved |
| --- | --- | ---: |
| engine's copy | none beyond the sign question | 93 |
| recovered, as frozen | 1 + parts evaluated / 8, every k and every term | 84 |
| recovered, stopping folds early | the same, but "for every" stops at the first failure and "for some" at the first success | 90 |
| recovered, not charged (as the copy) | 1 | 93 |
| termwise written out in the language (`el.TERMWISE`) | 1 + parts evaluated / 8 | 91 |

For the two recovered gcd programs no part can be undefined, so stopping early gives the same answers. **The recovered
gcd test is as good as the copy; what it costs to run is the limit.** Stopping early wins back 11 of the 14 claims.
The termwise bound written out exactly proves fewer claims (91) than the 4-node test the search found (93): under an
honest charge the simpler recovered test is the better one.

The follow-up added an option to stop folds early (`short=True` in `el.steps` and `recover.ProgramTest`); with it off,
the default, evaluation is unchanged. Replaying the frozen arm `gcd: levels + made #1134389190` with the current code
gave the same 84 claims, the same work (10,081,544) and the same verdict on every claim.

## Why method 5 sometimes found nothing

Traced for termwise seed 1134389190: round 1 found a test that fitted its 40 questions but was wrong on the full
answers. In round 2, with those counterexamples added, the beam returned nothing. It ranks partial conjunctions by the
yes answers they keep, so a sound clause covering part of the yes answers ("every coefficient positive") was crowded
out by full-coverage clauses that cannot be made sound. Refinement then stops at the first round that finds nothing.
The other two failures were not traced. Both causes are flaws in the method, not limits of the language.

## How to read it

- **H3 holds for these two pieces, and the efficiency question is where the work is.** Neither piece is in the
  language; both were rebuilt from boundary answers. Fair enumeration, the H1 baseline one level up, finds the small
  termwise replacement in 3 seconds. It cannot reach the 18-node gcd test, nor can plain bottom-up search: both stall at
  about 6 nodes. Guided search with the whole budget found the gcd argument in none of 6 runs.
- **What made gcd reachable were three generic tools:** abstraction (a fold counts as one node above it), learning
  conjunctions under a binder rather than searching whole trees, and counterexample-guided refinement. None mentions
  polynomials or divisibility. The variant builder for made counterexamples does: it knows what a constant term is.
- **Answers alone are not enough for soundness.** Search on the boundary's answers alone produced the only rejected
  certificates and the only large numbers of wrong yes answers at test time. Certified counterexamples the engine
  makes for itself removed them at no question cost.
- **Simpler beat supplied.** The termwise bound was far more than this claim set needs. The engine's 4-node
  replacement proves as many claims, and fewer than the full bound written out once both are charged.
- **A recovered method also needs a cheap way to run.** The gcd test is correct and loses claims through its cost. That
  makes compiling recovered tests (stopping early, or computing a gcd once instead of trying every k) the next
  efficiency step. It is the same move the ninth comparison found with learning against asking.

## What was supplied

| Piece | Kind |
| --- | --- |
| The language: 7 leaves, 14 operations, 6 folds over 4 contexts, with or without a filter (69 symbols, about 6.1 bits a node) | interface |
| k from 2 to 31 | setting |
| The rule "no wrong yes on any answer", and preferring coverage then size | learning |
| The five search methods, including the beam, the conjunction form and refinement | search |
| The variant builder for made counterexamples (scales coefficients; sets a constant to make a zero) | search, domain-aware |
| The charge for running a recovered test | setting |

In bits: the recovered termwise replacement is 4 nodes (about 24 bits) and the gcd test 18 (about 110). The ninth
comparison chose among 25 tests written by hand.

## What changed in the engine

- [`engine/elementary.py`](../../engine/elementary.py): the language, an exact evaluator that counts the parts it
  evaluates, and a vectorised evaluator for search.
- [`engine/recover.py`](../../engine/recover.py): the five methods, made counterexamples, refinement and
  `ProgramTest`, which runs a recovered program in a switched-off slot.
- `engine/claims.py`: a substitute slot for the gcd test (used only when `gcd` is switched off).
- `boundary/box.py`: `never_zero`, the boundary's own equation argument asked as a question.

With nothing switched off the engine is unchanged.
