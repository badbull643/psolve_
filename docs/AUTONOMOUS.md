# Can PSolver construct a method it needs later?

**Yes, within a supplied experiment language.** The worker constructed a prefix formula after a failed job. Its expression became available to later searches and enabled two new formulas. The strongest evidence comes from comparing against the same researcher with access to earlier programs removed during construction. The broad external score alone would give a misleading impression of how much learning matters.

This is an opt-in CPU experiment. The comparison ran against an [unchanged RC1 checkout](https://github.com/badbull643/psolve_/commit/2b215405f943ab4261f237ee8f9c67878e463c24). The [protocol](../harness/autonomous/PROTOCOL.md) and tested implementation are in [63b3094](https://github.com/badbull643/psolve_/commit/63b30945a2a31768ca8dfcf6d41cc272c839125f). The follow-up experiments and tests were added afterwards. V1, V2 and RC1 remain available. The original minimal-foundation experiment is separate.

## The strongest result

The developer chose three related nested sums for a controlled experiment after pilot runs. Each training job exhausted its solve budget. The research worker received no successful answer on those three jobs. It generated local problems, observed the terms with its own interpreter and searched for a program P such that P(x) − P(x−1) equals the summand. The [actual research records](../harness/autonomous/results/lineage.json) show nominations, a refutation and later use of earlier expressions during construction.

| Failed subproblem | Worker construction, simplified | Evidence |
|---|---|---|
| Sum of x | T(x) = x(x+1)/2 | First proposed x divided by 2/(x+1). A backwards probe at −1 revealed division by zero. Search restarted with the counterexample. |
| Sum of x³ | T(x)² | The search reused T twice. Flat search exhausted its allowance. |
| Sum of x³+x | T(x)²+T(x) | Both earlier expressions occur as subtrees. Flat search again exhausted its allowance. |

These are rediscoveries of known identities. None of the three formulas is in the new worker's search instructions. Its arithmetic operators, coordinates, prefix question, verification procedure and grammar search come from supplied code. Earlier programs are available as expression trees and subexpressions. The dependency records show structural inclusion. The flat comparison tests whether permitting prior models and abstraction actually helped under this budget.

After training, the CLI exited. Each worker reloaded its own database and ran without knowledge updates. The 36 new inputs included 18 nested totals and 18 threshold counts. The outer operation in the counts never appeared in training. The researcher answered all 18 in each group. Flat answered six in each group.

| Worker | Correct out of 36 | Acquisition work including failed solves | Test work |
|---|---:|---:|---:|
| RC1 | 0 | 300,000 | 3,600,000 |
| Empty frozen research worker | 0 | 300,000 | 3,600,000 |
| Memory only | 0 | 300,000 | 3,600,000 |
| Rebuild on every job | 12 | 251,356 | 3,193,076 |
| Flat learning | 12 | 692,929 | 2,799,368 |
| Learning with prior programs | **36** | **342,861** | **1,444,666** |

Each solve had 100,000 units. Even including acquisition the live run cost 1,787,527 units versus 3,492,297 flat. [First run](../harness/autonomous/results/first.json) · [Reversed training](../harness/autonomous/results/reverse.json)

### Where the result breaks

Reversing just the three training questions dropped live performance to **12/36**. The simpler method arrived too late. In a separate [follow-up](../harness/autonomous/results/reopen.json) on fresh databases, the harness allowed up to three study slices before evaluation. The researcher selected both pending questions and recovered **36/36** in two slices costing 38,362 extra units. This time it formed T(1+T) first, then subtracted T to obtain T². Flat stayed at 12. The researcher schedules the questions. The harness explicitly supplied the extra research time. A second [sensitivity run](../harness/autonomous/results/sensitivity.json) with one million solve units retained the original 36 versus 12 gap. All of these tests use the same mathematical structures.

## External comparison

The previous 192 questions served as training. We then locked the databases and evaluated 192 fresh instances from the same eight [Reasoning Gym](https://github.com/open-thought/reasoning-gym/tree/e6afae9dd186f1590addfc58262f6d8fad031ba6) generators. Each family contributed 24 questions. The exact prior exclusion list contained 1,404 task fingerprints. Two repeats were skipped. We used the earlier translations, recomputed the answer keys separately and checked types and values. The experiment languages were informed by the earlier failures. These are new instances of known families, translated into PSolver missions. They do not measure general mathematics or natural language understanding.

| Worker | Training solves | Locked solves | Locked work |
|---|---:|---:|---:|
| V1 | 82 | 85 | 32,416,454 |
| RC1 | 154 | 157 | 39,878,847 |
| Empty frozen research worker | 154 | 157 | 39,880,233 |
| Memory only | 154 | 157 | 39,880,233 |
| Rebuild on every job | 191 | 191 | 12,463,185 |
| Flat learning | 189 | 191 | 12,395,914 |
| Learning with prior programs | 189 | **191** | **12,395,914** |

RC1 retained 144 solves in six families, plus 13 schedules and zero prime intervals. The live worker solved all 24 schedules and 23 prime intervals. It kept every RC1 solve and gained 34. The interval from 818 through 8,841 exhausted the new route's allowance and the remaining RC1 fallback. There were no wrong submissions. During acquisition the first failure of each supported type took a full solve allowance before research began.

**Flat and fresh synthesis matched the external score.** The live worker spent 27,166,105 units across training and testing, versus 25,402,265 for fresh synthesis. Persistent learning did not repay its cost here. Most of the benefit came from providing new ways to represent and execute a problem. [Paired figures](../harness/autonomous/results/external.json)

In a separate [development replay](../harness/autonomous/results/regression.json), RC1 and an empty research worker each solved 272/272 for 18,686,838 units. Starting with the external worker's populated state still yielded 272/272 and cost 19,122,143 units, up 2.3%. The 24-job transfer queue alone rose from 282,764 to 572,477. The extra dispatch and the different inherited state can be costly even when no answers change.

## What is implemented

1. [Session](../research.py). The normal V1 transaction and independent checker are retained. A learned attempt can spend up to 80% of the solve ceiling. If it cannot produce a certified candidate, the remaining allowance goes to RC1. This can still cause a regression under a tight budget. A candidate consumes the ordinary submission. Rejection disables that method in live mode. There is no second free guess.
2. [Research queue](../engine/inquiry/lab.py). Unsolved statements and failure reasons persist even without research allowance. The scheduler prefers fewest attempts, then greatest observed solve expenditure, then oldest entry. A new method or a higher allowance can reopen a deferred job. It stores at most 32 questions and 32 methods. The oldest question is displaced at capacity. A single study slice costs at most 180,000 units. An interrupted search restarts from its statement and current library.
3. [Local experiments](../engine/inquiry/spaces.py). The supplied code chooses which kinds of questions it can ask. For a nested additive fold over an affine equality or remainder relation it samples a small grid. It exposes the inner coordinate, quotient and linear coefficients. For comparisons over permutations it perturbs argument positions and measures conflicts. For a [polynomial sum](../engine/inquiry/prefix.py) it samples forward and backward prefixes. The original reference and the record ID never enter synthesis.
4. [Archive integration](PROVENANCE.md). The CP70 B arena and exact execution machinery are shared with RC1. The worker directly uses the archived CP84 [Inquiry](https://github.com/badbull643/Psolverproj/blob/31ec44742191dd2f849f8eac611193df8e04c201/CP84/full_engine/psolve/b_inquiry.py), b_generations and b_laboratory through their byte-identical copies in this tree. These provide arithmetic expression enumeration, observational alias splitting, challenge selection, prior theories as grammar terminals and learned hole selectors. The study measured reuse of earlier programs. It did not isolate a benefit from the learned selectors or prove improvement of the research algorithm itself.
5. [Independent checks at use](../engine/inquiry/certify.py). An empirical fit is a proposal. On the divisibility examples the researcher found the product of two fields. The supplied executor interchanges loops and symbolically checks that the learned affine image covers exactly the allowed column at each inner index, then applies the original bounds and parent fold. On order examples it learned to read the second incidence count. The supplied executor tries extreme assignments. It must produce a full satisfying permutation or a subset where every possible extreme conflicts. The prefix checker bounds polynomial degree syntactically, rejects variable denominators and tests the difference identity at more distinct sites than its degree. The original grading boundary still checks the final answer.
6. The researcher does not invent new proof systems, arbitrary Python, new experiment languages, a complete sieve or a graph algorithm unaided. Unknown structures can remain deferred indefinitely. The next useful test would withhold entire structures and measure whether the worker can itself construct a new question representation.

## Run it

Use Python 3.12 from the repository root. A queue is JSON Lines with a mission and optional id and reference. Give an explicit acquisition allowance above the per-task solve shares. The base worker reserves those shares before spending on research.

```sh
mkdir -p scratch
python3 solve.py research --db scratch/lab.db --queue jobs.jsonl --details \
  --budget 11800000 --per-task 1000000 --research-budget 1800000
python3 solve.py research --db scratch/lab.db --status --history 5
python3 solve.py research --db scratch/lab.db --study --budget 180000
python3 solve.py research --db scratch/lab.db --mode frozen --queue later.jsonl \
  --budget 10000000 --research-budget 0
```

Run study only when questions are pending. Use `--mode flat` for the flat control, including offline study. Use separate databases for distinct experiments. Rollback restores one prior state and retains work records. Frozen uses whatever knowledge is already in its database. Fresh synthesises inside the solve cap with no persistent knowledge on an empty database. Metered work includes unsuccessful searches but excludes SQLite, startup and external grading. Raw timing includes process startup and is sensitive to concurrency.

### Reproduce the comparisons

From a clone with RC1 in its history, use new output directories. The algebra campaign generates its own references by direct accumulation. The two external input folders each contain missions.jsonl and references.json with disjoint content hashes. Original draw seeds were 16898923775685365584 and 18158854960627901629. The raw evidence archive includes both sets of inputs.

```sh
git worktree add --detach ../rc1 2b215405f943ab4261f237ee8f9c67878e463c24
sh tests/run_all.sh
H=harness/autonomous
S=11006718067608991976
python3 "$H/campaign.py" --rc1 ../rc1 --seed "$S" --out scratch/first
python3 "$H/audit.py" scratch/first --out scratch/paired.json
python3 "$H/campaign.py" --rc1 ../rc1 --seed "$S" --reverse --out scratch/reverse
python3 "$H/revisit.py" --seed "$S" --out scratch/reopen
python3 "$H/budget.py" --rc1 ../rc1 --seed "$S" --out scratch/sensitivity
python3 "$H/campaign.py" --rc1 ../rc1 --external inputs/train inputs/test --out scratch/external
python3 "$H/regression.py" --rc1 ../rc1 --trained scratch/external/live/worker.db --out scratch/release
```
