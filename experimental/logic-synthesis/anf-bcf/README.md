# ANF and BCF as one Shannon recursion

This folder exposes the common shape behind two normal-form algorithms:

- the **Möbius transform** that computes the algebraic normal form (ANF);
- **Brown's recursive multiplication** that computes the Blake canonical
  form (BCF).

Both are divide-and-conquer algorithms over a complete truth table.  At
each step they split the table along the least significant variable into
the cofactors

```
f₀ = f[x := 0]        f₁ = f[x := 1]
```

transform each cofactor recursively, and combine the two results.  Only
the combination rule belongs to the normal form.

## The generic recursion

`shannon.metta` contains the control structure and nothing else:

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

## ANF: the deferred Möbius transform

`anf-instance.metta` supplies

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

`bcf-instance.metta` reuses the operations of the sibling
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

`bcf.metta` itself remains available as the direct implementation for
comparison.

## Files

- `shannon.metta` — generic Shannon recursion and table splitting.
- `anf-instance.metta` — ANF formula algebra, `anf-combine`,
  `anf-shannon`.
- `bcf-instance.metta` — BCF combine, `bcf-shannon`.
- `anf-bcf.metta` — entry point loading both specializations.
- `benchmarks.metta` — shared truth-table builders.
- `test-anf-bcf.metta` — unit and property tests.
- `test-anf-bcf-{disjunction,majority,parity,multiplex}.metta` — the
  four ported problem benchmarks.

## Tests

Run from this directory:

```sh
sh ~/Work/TrueAGI/PeTTa/run.sh ./test-anf-bcf.metta
```

The suite checks:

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

The four problem benchmarks print both specializations.  They are
counterparts of the existing `test-anf-mobius-*` and `test-bcf-*` files;
defaults are chosen so that both answers stay manageable:

| Problem | `(N)` | ANF size | BCF size |
|---|---|---|---|
| disjunction | 6 | 2⁶−1 = 63 cubes | 6 cubes |
| majority | 5 | 15 cubes | 10 primes |
| parity | 6 | 7 cubes | 2⁵ = 32 minterms |
| multiplex | 3 | 27 cubes | 27 primes |

The contrast is the point: the same Shannon recursion produces very
different normal forms, with the ANF side favouring parity and the BCF
side favouring disjunction.
