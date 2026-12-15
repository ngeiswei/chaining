# Curtis / Ashenhurst / bi-decomposition

This folder is a small exact-search prototype for **minimal factored forms
via recursive Ashenhurst decomposition and two-block bi-decomposition**.

A factored form is represented with `∧`, `∨`, `¬` and the constants `𝔽`
and `𝕋`.  The cost is the number of variable occurrences (literals); a
negated literal still counts once and constants count zero.

## The decomposition

For a function `f` over variables `X`, choose a non-empty proper bound set
`B` and let `F = X \ B`.  For every assignment `β` to `B`, form the
cofactor

```
g_β(F) = f(β, F)
```

Group equal cofactors into `ν` classes.  With `k = ⌈log₂ ν⌉`, encode the
class of `β` by `k` bits `G(B)`, and let `H(k, F)` be the corresponding
cofactor.  Then

```
f(B, F) = H(G(B), F)
```

The code searches:

- every non-empty proper bound set;
- every injective assignment of `k`-bit codes to the `ν` classes;
- recursively, the factored forms of the `G` bits and of `H`;
- substitution of `G` into `H`.

A decomposition is used only when `k < |B|`, which makes `H` have fewer
variables than `f`; then both recursive calls are on strictly smaller
variable sets.  The result is compared with a direct DNF and with the
direct BCF implementation, which serve as upper bounds.

## Two-block bi-decomposition

The search also considers non-disjoint bi-decompositions

```
f = g op h,        op ∈ {∨, ∧}
```

using a ternary partition of the variables:

- `S`: shared by `g` and `h`;
- `G`: only in `g`;
- `H`: only in `h`.

For OR, `g` is the maximal implicant of `f` over the `G+S` variables and
`h` is the residual on `H+S`, with don't-care entries wherever `g`
already makes the output true.  All completions of those don't-cares are
tried.  AND is the same construction applied to the complement of `f`.

Every bi-decomposition candidate is evaluated against the original truth
table before it is accepted, so an inconsistent completion cannot leak
into the result.

## Example

For

```
f(x₁,x₂,x₃,x₄) = (x₁∧x₂) ∨ (x₃∧x₄)
```

taking `B = {x₁,x₂}` gives cofactors `x₃∧x₄` for `00,01,10` and `1` for
`11`, so `ν = 2`.  The result is

```
(∨ (∧ x₁ x₂) (∧ x₃ x₄))
```

with four literals.  The Shannon decision-tree formula has seven, because
it duplicates `x₃∧x₄` in its two branches.

## Comparison with ANF, BCF and ROBDD

The table compares the four representations on the same complete truth
tables.  **Size** is the number of literals in the returned formula
(for ANF, BCF and ROBDD formulas as well as the Curtis factored form), so
the numbers are comparable even though the connectives differ
(`⊻` for ANF; `∧`, `∨`, `¬` for BCF, ROBDD and Curtis).  **Time** is the
solver time measured with `current-time` around the algorithm call only;
PeTTa startup and truth-table construction are excluded.  A dash means
that the exhaustive Curtis search was not run because the previous N
already exceeded 120 seconds.

All numbers are approximate and machine-dependent.

### Disjunction

| N | ANF size | ANF time | BCF size | BCF time | ROBDD size | ROBDD time | Curtis size | Curtis time |
|---|---|---|---|---|---|---|---|---|
| 2 | 4 | 0.13 ms | 2 | 0.12 ms | 2 | 0.12 ms | 2 | 0.36 ms |
| 3 | 12 | 0.23 ms | 3 | 0.32 ms | 3 | 0.21 ms | 3 | 1.06 ms |
| 4 | 32 | 0.60 ms | 4 | 0.64 ms | 4 | 0.48 ms | 4 | 2.42 ms |
| 5 | 80 | 1.50 ms | 5 | 1.24 ms | 5 | 1.14 ms | 5 | 6.04 ms |
| 6 | 192 | 2.92 ms | 6 | 3.09 ms | 6 | 2.84 ms | 6 | 14.36 ms |

### Majority

| N | ANF size | ANF time | BCF size | BCF time | ROBDD size | ROBDD time | Curtis size | Curtis time |
|---|---|---|---|---|---|---|---|---|
| 2 | 2 | 0.12 ms | 2 | 0.12 ms | 2 | 0.13 ms | 2 | 0.38 ms |
| 3 | 6 | 0.25 ms | 6 | 0.27 ms | 6 | 0.24 ms | 5 | 159.55 ms |
| 4 | 16 | 0.69 ms | 12 | 0.74 ms | 11 | 0.75 ms | — | >120 s |
| 5 | 50 | 2.00 ms | 30 | 2.77 ms | 24 | 1.89 ms | — | >120 s |
| 6 | 60 | 5.44 ms | 60 | 9.40 ms | 43 | 5.16 ms | — | — |

### Parity

| N | ANF size | ANF time | BCF size | BCF time | ROBDD size | ROBDD time | Curtis size | Curtis time |
|---|---|---|---|---|---|---|---|---|
| 2 | 2 | 0.13 ms | 4 | 0.20 ms | 4 | 0.12 ms | 4 | 9.09 ms |
| 3 | 3 | 0.25 ms | 12 | 0.33 ms | 10 | 0.25 ms | 10 | 271.78 ms |
| 4 | 4 | 0.68 ms | 32 | 1.26 ms | 22 | 0.69 ms | 8 | 8.05 s |
| 5 | 5 | 2.01 ms | 80 | 5.95 ms | 46 | 2.02 ms | — | >120 s |
| 6 | 6 | 5.87 ms | 192 | 33.82 ms | 94 | 5.68 ms | — | — |

### Multiplexer

| N | ANF size | ANF time | BCF size | BCF time | ROBDD size | ROBDD time | Curtis size | Curtis time |
|---|---|---|---|---|---|---|---|---|
| 1 | 5 | 0.18 ms | 6 | 0.20 ms | 4 | 0.21 ms | 4 | 144.13 ms |
| 2 | 21 | 1.94 ms | 28 | 2.23 ms | 10 | 1.86 ms | — | >120 s |
| 3 | 81 | 114.59 ms | 118 | 123.22 ms | 22 | 116.92 ms | — | — |

The comparison makes the trade-off clear: ANF/BCF/ROBDD have a fixed
normal-form recursion whose time is essentially linear in the truth-table
size (with output size dominating for parity and disjunction), while the
Curtis search spends time exploring bound sets, code assignments, bi
partitions and don't-care completions to produce a much smaller factored
formula.  Its current exhaustive formulation is therefore useful for small
functions and for studying the decomposition principle, not for large N.

## Scope and limitations

This is deliberately a small, readable prototype:

- the search covers disjoint Ashenhurst decomposition plus **two-block**
  bi-decomposition with shared variables; full k-block Curtis
  decomposition with more than two inner functions is not implemented;
- all bound sets, code assignments, ternary partitions and don't-care
  completions are searched exhaustively, which is only practical for
  small functions;
- function tables are complete; user-specified don't-cares are not
  supported (the don't-cares used by bi-decomposition are generated
  internally);
- unused class codes are filled with `0`;
- there is no DAG sharing or memoization;
- the result is minimal within this search space plus the DNF/BCF upper
  bounds, not necessarily a globally minimal factored form over all
  algebraic factorizations.

For example, majority-of-three is now found in its 5-literal form
`(a∧b) ∨ (c∧(a∨b))`; the previous disjoint-only prototype returned the
6-literal BCF.

## Files and tests

- `curtis.metta` — the decomposition search.
- `test-curtis.metta` — unit tests, exact examples, the majority
  bi-decomposition, and every three-variable truth table checked against
  its formula.
- `test-curtis-{disjunction,majority,parity,multiplex}.metta` — the four
  problem tests on complete truth tables.  Their defaults are N=4, N=3,
  N=3 and N=1 respectively; larger N values are covered by the comparison
  table above.

Run from this directory:

```sh
sh ~/Work/TrueAGI/PeTTa/run.sh ./test-curtis.metta
```

A result from `curtis-minimal` is a pair `(, cost formula)`; `curtis`
returns the formula alone.
