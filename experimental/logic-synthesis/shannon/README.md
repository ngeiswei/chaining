# One Shannon recursion: ANF, BCF and ROBDD

This folder exposes the common shape behind three representation algorithms:

- the **Möbius transform** that computes the algebraic normal form (ANF);
- **Brown's recursive multiplication** that computes the Blake canonical
  form (BCF);
- a **reduced ordered BDD** (ROBDD) style combine that emits a multi-level
  ∧/∨/¬ formula directly.

Both are divide-and-conquer algorithms over a complete truth table.  At
each step they split the table along the least significant variable into
the cofactors

```
f₀ = f[x := 0]        f₁ = f[x := 1]
```

transform each cofactor recursively, and combine the two results.  Only
the combination rule belongs to the normal form.

## The generic recursion

`shannon.metta` contains the control structure:

```metta
(shannon variables outputs combine one zero)
```

- `variables` — the variables, first variable = least significant bit;
- `outputs` — the truth table in minterm order (2ⁿ entries);
- `combine` — `(combine x f0 f1)`, the normal-form-specific rule;
- `one`, `zero` — the formulas for the constant true and false leaves.

The recursion is

```
T(f) = combine(x, T(f₀), T(f₁))
```

with the base case

```
T(constant true) = one
T(constant false) = zero
```

The combine argument is applied as a function (`($combine $v $f₀ $f₁)`),
so each specialization can pass its own ordinary MeTTa function.

There is no memoization built into `shannon`.  Repeated cofactors are
recomputed; the exercise is the generic recursive scheme, and a reasoning
layer can add memoization uniformly later.

## ANF: the deferred Möbius transform

`anf.metta` supplies

```
A₀ = ANF(f₀)        A₁ = ANF(f₁)

ANF(f) = A₀ ⊻ x·(A₀ ⊻ A₁)
```

This is the deferred form of the usual fast Möbius step

```
A₀ ⊻ x·ANF(f₀ ⊻ f₁)
```

because ANF is linear over GF(2):

```
ANF(f₀ ⊻ f₁) = A₀ ⊻ A₁
```

The table is therefore never modified before the recursive call.  The XOR
between the two cofactors is applied as a compensatory operation on the
two returned formulas.  That is what makes the ANF recursion structurally
identical to the BCF one.

The ANF formula representation is the same as in
[anf-mobius.metta](../anf/anf-mobius.metta):

```
𝔽                 false, the empty exclusive sum
𝕋                 true, the empty conjunction
$v                 positive literal
(∧ $l $c)          cube, right-associated, literals ordered by @<
(⊻ $c $f)          exclusive sum, right-associated, cubes ordered by @<
```

`anf-concat` is the XOR of two sorted ANF formulas, cancelling equal
cubes.  `anf-prefix` multiplies a formula by one variable.  The ANF
specialization is implemented locally rather than importing
`anf-mobius.metta`, because that file consults a Prolog helper through a
working-directory-relative path that does not resolve from this sibling
folder.

The public entry point is

```metta
(anf-shannon variables table)
```

with `table` of the usual form `(,(indices) (outputs))`.

## BCF: Brown's combine

`bcf.metta` reuses the operations of the sibling
[bcf package](../bcf/bcf.metta) and supplies

```
P₀ = BCF(f₀)        P₁ = BCF(f₁)

H  = ABS(P₀ × P₁)
G₀ = x·ABSREL(P₁, P₀)
G₁ = ¬x·ABSREL(P₀, P₁)

BCF(f) = ABS(H) ⊎ G₀ ⊎ G₁
```

This is Brown, *Boolean Reasoning*, Theorem 3.6.1, equations
(3.15)–(3.18).  `H` contributes the x-free prime implicants — the
consensus terms across the split variable — and `ABSREL` removes G terms
already covered by them.

Unlike the ANF combination, the BCF combination is nonlinear: it
multiplies the two results, adds consensus terms, filters, and absorbs.
There is no pointwise table transform that would commute with it, so the
correction must be applied after both recursive calls.

The public entry point is

```metta
(bcf-shannon variables table)
```

The sibling [bcf package](../bcf/bcf.metta) remains available as the
direct implementation for comparison.

## ROBDD: a multi-level specialization

`robdd.metta` uses the generic Shannon split with a combine that expands
the decision step directly:

```
combine(x, f0, f1) = ite(x, f1, f0)
                   = (x ∧ f1) ∨ (¬x ∧ f0)
```

The expansion is done inside the combine, with the constant cases
simplified:

- `ite(x, 1, 0) → x`
- `ite(x, 0, 1) → ¬x`
- `ite(x, 1, e) → x ∨ e`
- `ite(x, 0, e) → ¬x ∧ e`
- `ite(x, t, 1) → ¬x ∨ t`
- `ite(x, t, 0) → x ∧ t`
- equal branches → the branch.

There are therefore no `ite` nodes and no separate conversion pass: every
recursive result is already a ∧/∨/¬ formula.  The variable list is the
global order: the first variable is tested first, so an `@<`-ordered
variable list gives the standard BDD order.

`robdd.metta` contains no Shannon recursion of its own; `robdd` is

```metta
(shannon variables outputs robdd-combine 𝕋 𝔽)
```

No memoization or unique table is built in.  Repeated cofactors are
recomputed, which keeps the specialization to the bare combine; the
eventual reasoning layer can add sharing uniformly to `shannon`.

## Files

- `shannon.metta` — generic Shannon recursion and table splitting.
- `anf.metta` — ANF formula algebra, `anf-combine`, `anf-shannon`.
- `bcf.metta` — BCF formula algebra and combine, `bcf-shannon`.
- `robdd.metta` — ROBDD-style combine that emits ∧/∨/¬ directly, built on `shannon`.
- `benchmarks.metta` — shared truth-table builders.
- `test-anf-bcf.metta` — ANF/BCF unit and property tests.
- `test-robdd.metta` — ROBDD-combine unit and property tests.
- `test-robdd-utils.metta` — truth-table evaluation helpers for the
  ite-free formulas.
- `test-shannon-{disjunction,majority,parity,multiplex}.metta` — one
  file per problem, exercising ANF, BCF and ROBDD on the same table.

## Tests

Run from this directory:

```sh
sh ~/Work/TrueAGI/PeTTa/run.sh ./test-anf-bcf.metta
sh ~/Work/TrueAGI/PeTTa/run.sh ./test-robdd.metta
sh ~/Work/TrueAGI/PeTTa/run.sh ./test-shannon-disjunction.metta
sh ~/Work/TrueAGI/PeTTa/run.sh ./test-shannon-majority.metta
sh ~/Work/TrueAGI/PeTTa/run.sh ./test-shannon-parity.metta
sh ~/Work/TrueAGI/PeTTa/run.sh ./test-shannon-multiplex.metta
```

The ANF/BCF suite checks:

1. the generic recursion with a toy combine that records its recursion
   tree;
2. the ANF formula operations, including the ordering subtlety that
   prefixing can turn `𝕋` into an atom and a cube into a conjunction;
3. every Boolean function of arity 0–3:
   - ANF against an independent subset/Möbius oracle
     `a_S = ⊕_{T ⊆ S} f(T)`;
   - BCF against the direct `bcf.metta` implementation;
4. larger parity/majority/disjunction examples and the five-variable
   parity case.

The ROBDD tests additionally check:

- the ite-expansion/combine rules;
- exact small formulas;
- every function of arity 0–3: the formula matches the truth table and
  contains no `ite`;
- parity/majority/disjunction of several variables.

The four `test-shannon-*` files run the same table through all three
specializations.  Their defaults are chosen so the outputs stay
manageable and the ANF/BCF contrast remains visible:

| Problem | `(N)` | ANF size | BCF size |
|---|---|---|---|
| disjunction | 6 | 2⁶−1 = 63 cubes | 6 cubes |
| majority | 5 | 15 cubes | 10 primes |
| parity | 5 | 6 cubes | 2⁴ = 16 minterms |
| multiplex | 3 | 27 cubes | 27 primes |

Each file prints the ANF, BCF and ROBDD formulas, asserts that the
generic BCF is the direct BCF, and asserts that the ROBDD formula matches
the truth table and contains no `ite`.  Parity is kept at N=5 because its
un-memoized expanded ROBDD formula grows quickly.

