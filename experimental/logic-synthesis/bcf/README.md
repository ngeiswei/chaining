# Blake Canonical Form (BCF) from a truth table

## Definition

The *Blake canonical form* of a Boolean function is the disjunction of
**all** its prime implicants.  It is also called the *complete sum of
prime implicants* or the *disjunctive prime form* (Blake, "Canonical
expressions in Boolean algebra", 1937; Brown, *Boolean Reasoning*,
Chapter 3).

Unlike a minimal sum of products, the BCF is **canonical**: it is
unique up to the order of its terms.  It is usually larger than a
minimal sum.  Every minimal sum is obtained from the BCF by deleting
terms, which is a set-cover problem and therefore NP-hard.  For
example, the multiplexer `¬a·d0 ∨ a·d1` has the BCF

```
(∨ (∧ a d1) (∨ (∧ d0 d1) (∧ (¬ a) d0)))
```

with the consensus term `d0·d1`, which a minimal sum deletes.

## Files

- [bcf.metta](bcf.metta) — the implementation.
- [test-bcf.metta](test-bcf.metta) — unit tests, exhaustive tests for
  all functions of arity up to 3, and property tests for larger
  functions (parity, majority, disjunction, multiplexer).
- [test-bcf-grapher.metta](test-bcf-grapher.metta) — a
  self-contained copy of the implementation and all of the tests, for
  loading as one program in
  [MeTTaGrapher](https://mestto.github.io/MeTTa-Grapher/); it replaces
  `@<` with a portable `bcf-before?` because TSMeTTa does not expose
  `@<`.
- Problem benchmarks, mirroring the corresponding `test-anf-mobius-*`
  files: [test-bcf-disjunction.metta](test-bcf-disjunction.metta),
  [test-bcf-majority.metta](test-bcf-majority.metta),
  [test-bcf-parity.metta](test-bcf-parity.metta) and
  [test-bcf-multiplex.metta](test-bcf-multiplex.metta).  Each is driven
  by its `(N)` and prints the computed formula.

Run the tests from this directory (lists appear in the test helpers only
to build and read the truth tables):

```
sh ~/Work/TrueAGI/PeTTa/run.sh ./test-bcf.metta
```

The test file uses PeTTa's `test` form; every check prints `✅` when it
passes.

## Representation

The truth table is represented as in
[anf-mobius.metta](../anf/anf-mobius.metta):

```
(, (Cons 0 ... Nil) (Cons ⊤ ... Nil))
```

The output column is in minterm order: the `i`-th output is the value
at index `i`, and the `j`-th variable of the variable list stands for
bit `j` of the index.  The first variable is therefore the least
significant bit.  The table must be **complete** (2ⁿ outputs for n
variables), and the variable list must be ordered by increasing `@<`.
The index column is accepted for compatibility but is not needed: the
row order is the minterm order.

The formula is represented as

```
𝔽                     false, the empty disjunction
𝕋                     true, the empty conjunction
$v, (¬ $v)             literals
(∧ $l $c)              cube, a right-associated conjunction
(∨ $c $f)              disjunction, right-associated
```

A cube is a right-associated conjunction of literals with at most one
literal per variable, the literals ordered by increasing variable
under `@<`, as the ANF code orders its cubes.  `𝕋` is the empty cube
(the constant true).  A cube of a single literal is the literal alone,
not `(∧ $l 𝕋)`.  The cubes of a disjunction are sorted by increasing
`@<`, so the output is deterministic and canonical.

## Algorithm

The implementation is the **recursive multiplication** algorithm of
Brown, *Boolean Reasoning*, Section 3.6.1, Theorem 3.6.1, equations
(3.13)–(3.18).

For a variable `x` and the cofactors

```
f₀ = f[x := 0]        f₁ = f[x := 1]
```

Shannon's expansion gives

```
f = (¬x ∨ f₁) ∧ (x ∨ f₀).
```

Multiplying the two Blake canonical forms term by term and absorbing
the absorbed terms gives

```
G = ¬x · BCF(f₀) ⊎ x · BCF(f₁)        (terms containing x or ¬x)
H = BCF(f₀) × BCF(f₁)                  (term-by-term products)

BCF(f) = ABS(H) ⊎ ABSREL(G, ABS(H))
```

where `ABS` deletes absorbed terms and `ABSREL(P, Q)` deletes from `P`
the terms absorbed by a term of `Q`.  No term of `G` absorbs another
term of `G`, and no term of `G` absorbs a term of `H`; so only
absorption within `H` and absorption of `G`-terms by `H`-terms are
needed.

In terms of prime implicants:

- `x · p` is a prime implicant of `f` exactly when `p` is a prime
  implicant of `f₁` and `p` is not an implicant of `f₀`: otherwise the
  x-free implicant `p` (or a prime above it) covers `x · p`.
- `¬x · p` is a prime implicant of `f` exactly when `p` is a prime
  implicant of `f₀` and `p` is not an implicant of `f₁`.
- the x-free prime implicants of `f` are exactly the prime implicants
  of `f₀ · f₁`, computed as the term-by-term product of the two
  cofactors' prime implicants followed by absorption.

The recursion splits the table into its even entries (the cofactor
`f₀`) and its odd entries (the cofactor `f₁`), down to a single entry.
The base case is the constant true (`𝕋`) or false (no term).  The
constants are also handled by the recursion itself: an all-true
cofactor contributes the empty cube, which absorbs the terms containing
the split variable.

The whole computation is carried out on formulas.  `bcf` is the
recursion over the truth table and returns the disjunction of prime
implicants directly; it never builds a list of cubes.  The key
operations are the ones the code names:

| Operation | Meaning |
|---|---|
| `bcf-covers q p` | every literal of `q` is a literal of `p` (q covers p) |
| `bcf-insert-literal` | insert a literal in a cube, keeping it ordered, or `𝔽` on conflict |
| `bcf-cube-product` | conjunction of two cubes, or `𝔽` if they conflict |
| `bcf-merge` | disjunction of two formulas |
| `bcf-abs` | keep only the maximal terms, in `@<` order |
| `bcf-products` | term-by-term product of two formulas |
| `bcf-absrel` | delete from one formula the terms absorbed by another |
| `bcf-prefix` | multiply every term of a formula by one literal |
| `bcf` | the recursion, returning the absorbed and sorted formula |

Lists occur only in the truth table itself (its output column, and the
unused index column), which has to be traversed to split it into its
even and odd entries.

### Complexity

The recursion visits `2ⁿ` leaves, but its cost is governed by the number
of prime implicants, since products and absorptions dominate.  The
result itself may be exponentially large: parity on `n` variables has
`2ⁿ⁻¹` prime implicants, one per ON minterm.  This is inherent to the
BCF, not to the algorithm.

## Testing

The tests check the cube operations individually and a number of exact
formulas (including the truth table used in `anf-mobius.metta`).  They
also check `bcf` on whole families of truth tables against the defining
characterization of the BCF, without enumerating prime implicants:

1. the formula has the value prescribed by the truth table on every
   minterm;
2. no term of the formula absorbs another one;
3. the formula is *syllogistic*: the consensus of any two terms, when
   it exists, is covered by a term of the formula.

By Brown's Theorem A.3.1, a sum of products for a function is
syllogistic exactly when it contains every prime implicant of the
function.  That a check of pairwise consensuses (point 3) is equivalent
to syllogisticity is Brown's Theorem A.2.3.  Combined with points 1
and 2, this proves that the formula is the BCF.  The tests apply this to **all** Boolean functions of arity
0, 1, 2 and 3, and to parity, majority, disjunction and multiplexer
functions of larger arity.

## References

- A. Blake, *Canonical expressions in Boolean algebra*, PhD dissertation,
  University of Chicago, 1937.  Abstract: *Bulletin of the American
  Mathematical Society* 38 (1932), p. 805.  Review: *Journal of Symbolic
  Logic* 3(2) (1938), p. 93.  Corrections: *Journal of Symbolic Logic*
  3(3) (1938), pp. 112–113.
- F. M. Brown, *Boolean Reasoning: The Logic of Boolean Equations*,
  Kluwer, 1990; Dover, 2003; reissued 2012.  Chapter 3, "The Blake
  Canonical Form", pp. 71–86; Section 3.5 "Iterated Consensus"; Section
  3.6 "Multiplication"; Theorem 3.6.1, p. 81, equations (3.13)–(3.18),
  pp. 81–83; Section 3.6.2 "Combining multiplication and iterated
  consensus".
- W. V. Quine, "A way to simplify truth functions", *American
  Mathematical Monthly* 62(9) (1955), pp. 627–631.
- E. W. Samson and B. E. Mills, *Circuit minimization: algebra and
  algorithms for new Boolean canonical expressions*, AFCRC TR 54-21,
  Air Force Cambridge Research Center, 1954.
- K. Bing, "On simplifying truth-functional formulas", *Journal of
  Symbolic Logic* 21(3) (1956), pp. 253–254.
- C. E. Shannon, "A symbolic analysis of relay and switching circuits",
  *Transactions of the AIEE* 57 (1938), pp. 713–723, for the cofactor
  expansion.
- M. Mossé, H. Sha and L.-Y. Tan, "A Generalization of the Satisfiability
  Coding Lemma and Its Applications", *SAT 2022*, LIPIcs 236,
  9:1–9:18, for a near-optimal algorithm computing the BCF of a formula
  in conjunctive normal form (not of a truth table).
