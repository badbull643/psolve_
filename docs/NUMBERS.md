# Numbers from scratch on B objects

A theory exercise: building the naturals, integers, rationals and reals from B objects and the B3 families
([BASELINE.md](BASELINE.md)) alone, with no number supplied. Every construction below is a B3 program in
[`harness/theory/number_tower.py`](../harness/theory/number_tower.py), run on the reference interpreter
([`engine/genesis/b3.py`](../engine/genesis/b3.py)) and compared with ordinary arithmetic:

```sh
python3 harness/theory/number_tower.py     # 33 programs, 1,698 checks, about 5 seconds; all agree
```

The script also checks that no program uses a number operation (add, sub, mul, div, lt, le, eq, ne, range, iterate)
or a number as a quantity. The only numerals are positions: `child(p, 0)` and `drop(t, 0)` mean "the first", the
selectors of a pair. Booleans come from the compare family (`same`, `not`, `and`, `choose`).

## Naturals: collections of marks

A mark is the empty tuple `()`, and `empty` is `restrict(no, t)`, keeping none of a tuple's children. A natural is
a tuple of marks. Zero is `()`, and `succ(n) = push(n, mark)` adds one more child.

| Operation | Program | Family |
|---|---|---|
| a + b | `join(a, b)` | combine |
| drain(a, b) | `until(both nonempty, pair(rest a, rest b), pair(a, b))` takes a mark from each while both have one | repeat, separate, compare |
| a ≤ b | a is empty once drained | compare |
| a − b, when b ≤ a | what is left of a | separate |
| a · b | `fold(join(acc, b), (), a)`: one copy of b for each mark of a | repeat, combine |
| aᵇ | `fold(mul(acc, a), one, b)`: multiply by a once for each mark of b | repeat |
| a % b | `until(le(b, x), sub(x, b), a)`: take b away while at least b is left | repeat, compare, separate |
| a // b | the same loop, also counting each removal (a mark per removal) | repeat |
| gcd(a, b) | Euclid: `until(b nonempty, pair(b, a % b), pair(a, b))` | repeat |

Comparison needs no counting: drain pairs the marks of a and b one to one, and whichever runs out first is smaller.
The remainder program is the one the genesis search found for itself, `until(le(in1, x), sub(x, in1), in0)`; here
le and sub are themselves built from marks.

## Integers: a quotient of pairs

An integer is a pair (a, b) of naturals, read as a − b. Many pairs stand for the same integer: (5, 2), (4, 1) and
(3, 0) are all 3. The integers are their classes:

- **Group:** (a, b) and (c, d) are in one class when a + d = b + c.
- **Cancel:** drain both sides. What is left, (n, ()) or ((), n), is the class's representative, so two pairs are
  equal integers when their drained forms are the same object (`same`).

This is BASELINE's derived move, quotient = group then cancel. The check groups 49 pairs by their drained form and
finds exactly one class per value.

| Operation | Program | Family |
|---|---|---|
| a + b | `pair(join(a₁, b₁), join(a₂, b₂))` | combine |
| a · b | (a₁b₁ + a₂b₂, a₁b₂ + a₂b₁), from the naturals' mul and add | combine, repeat |
| −a | `reverse(a)`, swapping the pair | transform (permute) |

## Rationals: the same move again

A rational is a pair (p, q): p an integer, q a nonempty natural. (p, q) and (r, s) are equal when ps = qr. The
representative divides p and q by their gcd: `zquot` and `quot`, built from divmod. Equal rationals are equal
cancelled pairs.

| Operation | Program |
|---|---|
| x + y | (p₁q₂ + p₂q₁, q₁q₂) |
| x · y | (p₁p₂, q₁q₂) |
| 1/x | swap numerator and denominator (permute), the sign moving to the new numerator (`choose`) |

## Reals: rules instead of objects

Every B object is finite, so a real cannot be its infinite expansion. It can be a rule: a program that, given n
marks, returns a rational within 1/n of the real. A program is itself a B object (reify, the collect family), so
reals are B objects of a different kind: operations.

- **√2:** at n, the largest a with a² ≤ 2n², found by stepping a up from () while (a + 1)² ≤ 2n²:
  `until(le(succ(x)·succ(x), n·n + n·n), succ(x), ())`. It returns a/n, which is within 1/n of √2.
- **Addition** transforms rules: (f + g)(n) = f(2n) + g(2n), each within 1/(2n).

The price is equality. Two rules f and g are the same real when |f(n) − g(n)| ≤ 2/n for every n. Running the rules
can show that two reals differ (an n where they are further apart than that), but never that they are equal: the
check confirms √2 + √2 against 2·√2 at n = 1..8 and no further. Equality of reals is a statement for all n, so it
needs a proof, and the compare family becomes half computation and half proof obligation. In PSolver that is where
the step checker would come in, as it does already for claims over unbounded integers.

Two other standard forms fit B the same way:

- **A cut:** a yes/no rule on rationals, "is q below the real?".
- **Nested intervals:** a cycle in a question graph that unfolds as far as asked, the earlier spec's "filters for
  reals" and "cycles for infinite structures".

## Representation is a discovery

Marks are slow: a number n costs n children, and multiplying costs their product. Writing n as its remainders mod 2
(`bits`, built from divmod by two, checked for 0 to 39) is a change of coordinates, the transform family. On binary
digits, addition and multiplication cost about the number of digits, not the number. So a fast representation is
something an engine can construct and verify, by checking that the conversion commutes with the operations, rather
than something it must be given. The B2 instruction set (add, sub, mul, div, ...) is, from this point of view, a
supplied shortcut: these constructions, run on a fast representation.

## What the exercise shows

- **The seven families suffice for the number tower, each contributing one step:**

  | Step | Family |
  |---|---|
  | addition | combine |
  | subtraction and comparison | separate, compare |
  | multiplication and powers | repeat, transform |
  | integers and rationals | abstract (group then cancel) |
  | negation and reciprocals | permute |
  | reals | reify (operations as objects), with equality left to proof |
- **The derived moves BASELINE names are exactly the ones needed.** Quotient (group then cancel) is how ℤ and ℚ
  arise from pairs.
- **The boundary between computing and proving falls at the reals.** Below it, equality is the same-object test on
  cancelled representatives. At the reals it becomes a universal statement.

## From the tower to the engine

The engine now receives questions in this form ([`engine/genesis/defs.py`](../engine/genesis/defs.py)): naturals as
Z and S, arithmetic as equations by cases, and a question's count or total as a new definition, with the numbers in
the question kept as symbols. Its moves work on the definitions, and it proves for itself every fact it uses about
add and mul. See [the derivation results](../harness/bench/RESULTS_DERIVE.md).
