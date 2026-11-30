# The Fast ANF Transform

Computing the algebraic normal form of a Boolean function from its complete truth
table: what the fast algorithm is, why it works, and how to state it recursively.

---

## 0. The two objects, and the trick

A Boolean function on `n` variables is a map `f : 2^[n] → {0,1}` — the truth table.
Its **ANF** is the unique multilinear polynomial

```
f(x) = ⊕_{u ⊆ [n]} a_u · x^u ,    x^u := ∏_{j∈u} x_j ,   a_u ∈ {0,1}
```

Both the truth table and the coefficient vector `a` are **indexed by the same set**:
subsets of `[n]`. So the whole thing is a change of basis on `2^n`-bit vectors, given
by the `2^n × 2^n` matrix `M_n` with

```
M_n[u,v] = 1   iff   v ⊆ u
```

The single most important structural fact:

```
M_n = M_1 ⊗ M_1 ⊗ … ⊗ M_1   (n factors),    M_1 = [[1,0],
                                                     [1,1]]
```

Everything below is just "what does that Kronecker structure mean, operationally".

---

## 1. The definitional (slow) version: Möbius inversion

Directly from the definition:

```
a_u  =  ⊕_{v ⊆ u} f_v
```

i.e. `a_u` is the parity of `f` over the subcube `{v : v ⊆ u}`. Implementation as
stated:

```
anf_naive(f) = [ ⊕_{v ⊆ u} f_v  |  u ⊆ [n] ]
```

Cost `Σ_u 2^{|u|} = Σ_k C(n,k)·2^k = 3^n`.

This is the "explicit reasoning" version: it is *correct*, but it recomputes the same
sub-sums over and over. The fast algorithm is what you get when you stop duplicating
that work.

---

## 2. The one identity that makes it fast

Pick a variable `x`. Write the two **cofactors**

```
f₀ = f restricted to x = 0       (an (n−1)-variable function)
f₁ = f restricted to x = 1
```

and the **Boolean derivative**

```
∂f/∂x  :=  f₀ ⊕ f₁
```

Then, pointwise for every assignment of the other variables:

```
f  =  (1 ⊕ x)·f₀  ⊕  x·f₁                -- Shannon expansion, exact
   =  f₀ ⊕ x·f₀ ⊕ x·f₁                  -- distribute
   =  f₀ ⊕ x·(f₀ ⊕ f₁)                  -- x·f₀ ⊕ x·f₁ = x·(f₀⊕f₁)
   =  f₀ ⊕ x·(∂f/∂x)                    -- "Taylor at 0", exact
```

The last line is *already* an ANF-shaped statement: a term not containing `x`, plus
`x` times a term. Because ANF is unique, this forces the coefficients to split in two
halves:

```
ANF(f)  =  ANF(f₀)            -- all cubes NOT containing x
           ⊕
           x · ANF(∂f/∂x)     -- all cubes containing x
```

**That is the algorithm.** Two consequences, and this is the whole content:

- the "no `x`" half is just the ANF of the cofactor `f₀`;
- the "`x`" half is just the ANF of the derivative table `f₀ ⊕ f₁`;
- both are problems of size `n−1`.

Derivation from the coefficient formula (so you don't have to trust the algebra):
for `u` not containing `x`,

```
a_u       = ⊕_{v⊆u} f_v
          = ⊕_{v⊆u} (f₀)_v
          = (ANF f₀)_u                                            ✓

a_{u∪{x}} = ⊕_{w⊆u∪{x}} f_w
          = ⊕_{v⊆u} [ (f₀)_v ⊕ (f₁)_v ]
          = (ANF ∂f/∂x)_u                                         ✓
```

So this is not an analogy — it is the Möbius formula with the `2^{|u|}`-term sums
factored out.

---

## 3. The algorithm, functional style

Index the vector by an integer `i`, with **bit `j` of `i` = value of `x_j`**. Then
"cubes not containing `x_{n−1}`" are exactly the first half of the vector, and "cubes
containing it" are the second half. So no permutation is ever needed.

```haskell
-- f : vector of length 2^n over GF(2)
anf :: Vec -> Vec
anf f
  | length f == 1 = f                              -- n = 0 :  a_∅ = f
  | otherwise =
      let (f0, f1) = halve f                       -- cofactors wrt x_{n-1}
          a0       = anf f0                        -- cubes without x_{n-1}
          a1       = anf (zipWith xor f0 f1)       -- cubes with    x_{n-1}
      in  a0 ++ a1                                 -- recombine, same order
```

Three things to notice:

1. `halve` is just `take`/`drop` — the split is on the **highest** bit, so input *and*
   output stay in natural index order. There is no bit-reversal anywhere (unlike FFT
   folklore).
2. The merge is free: `++` is concatenation, no arithmetic.
3. The only work is `zipWith xor f0 f1`, i.e. `2^{n−1}` XORs at the top level.

Cost recurrence, therefore:

```
T(0) = 0
T(n) = 2·T(n−1) + 2^{n−1}
     ⇒  T(n) = n·2^{n−1}  =  (N/2)·log₂N ,      N = 2^n
```

Exactly `N/2` XORs per variable, `n` variables.

---

## 4. Unfolding the recursion: the butterfly as a fold

The recursion above is "decimation in frequency". Unfold it and you get one **level**
per variable. Each level is a pure map on the vector:

```haskell
-- eliminate variable x_j (bit j of the index)
level :: Int -> Vec -> Vec
level j f = [ if testBit i j
                then f !! i  `xor`  f !! (clearBit i j)   -- target ⊕= source
                else f !! i
            | i <- [0 .. 2^n - 1] ]
```

and the whole transform is a fold:

```haskell
anf f = foldl (flip level) f [0,1,..,n-1]     -- any order works
```

The step `level j` deserves two remarks:

- **It is an involution.** Apply `level j` twice: the odd positions become
  `f_i ⊕ f_k`, then `(f_i ⊕ f_k) ⊕ f_k = f_i`. Nothing else moves. Hence `M_1` is its
  own inverse, hence `M_n = M_n⁻¹`, hence **`anf` is its own inverse** (the
  ANF ↔ truth-table map is a self-inverse change of basis). That is a free
  correctness-check: `anf (anf f) == f`.
- **The levels commute.** `level i` and `level j` for `i ≠ j` act on different "tensor
  slots"; they are disjoint families of XORs. So `foldl`/`foldr`/any permutation of
  `[0..n-1]` gives the same result. This is *why* the highest-bit recursion (§3) and
  the increasing-`j` fold agree, and it is why the algorithm is embarrassingly
  parallel.

The `level` operation is the general 2×2 Kronecker factor:

```
out_top = a·f_top + b·f_bot
out_bot = c·f_top + d·f_bot
```

with `[[a,b],[c,d]] = M_1 = [[1,0],[1,1]]`, i.e. `out_top = f_top`,
`out_bot = f_top ⊕ f_bot`. One XOR. That is the whole butterfly:

```
 top half ────────────────►  top half
        ╲         ╱
         ╲  XOR  ╱
        ╱         ╲
bottom ──────────►⊕──────►  bottom half
```

---

## 5. Worked example (n = 3)

Index `i = x₁·4 + x₂·2 + x₃` (so bit 0 ↔ `x₃`, bit 2 ↔ `x₁`).

```
f = [1, 0, 1, 1, 0, 1, 1, 0]
```

```
split on x₁:   f₀ = [1,0,1,1],   f₁ = [0,1,1,0],   ∂f/∂x₁ = [1,1,0,1]

  anf f₀  = [1,1, 0,1]

  anf [1,1,0,1]
      split on x₂:  [1,1] , [0,1]   →   ∂ = [1,0]
      anf [1,1] = [1,0]        anf [1,0] = [1,1]
                                        = [1,0, 1,1]

concatenate:   a = [1,1,0,1 | 1,0,1,1]
```

Reading off the exponents:

```
a = 1,1,0,1,1,0,1,1
       ∅:1  x₃:1  x₂:0  x₂x₃:1  x₁:1  x₁x₃:0  x₁x₂:1  x₁x₂x₃:1

f(x) = 1 ⊕ x₃ ⊕ x₂x₃ ⊕ x₁ ⊕ x₁x₂ ⊕ x₁x₂x₃
```

which is exactly the ANF you would get by hand.

---

## 6. Why the naive is 3^n and this is n·2^n

Both compute the same `M_n`. The difference is that the definitional version, for each
output `a_u`, re-sums over all `v ⊆ u`, so a given `f_v` is re-added `2^{n−|v|}` times.
The recursion adds each `f_v` exactly once per level — and the "merge" of the two
half-transforms is a *single pointwise XOR of the two halves*, because the matrix
factors as a Kronecker product. Kronecker structure is precisely the licence to reuse a
half-size sub-transform twice and glue with one cheap pass.

Number of XORs: `n · N/2`, with `N = 2^n`. Since each output bit is a parity of up to
`N` inputs, and the transform is a Kronecker power, this is optimal up to a constant
(for the ±1 version, `N/2·log₂N` is a matching lower bound by Morgenstern's determinant
argument).

---

## 7. The general schema

Every transform built from a fixed `2×2` matrix `[[a,b],[c,d]]^⊗n` has the same proof,
with the level step

```
out_top = a·f_top + b·f_bot
out_bot = c·f_top + d·f_bot
```

| matrix | transform | notes |
| --- | --- | --- |
| `[[1,0],[1,1]]` over GF(2) | **this** (ANF / Möbius / zeta inversion) | self-inverse |
| `[[1,0],[1,1]]` over ℤ | subset-sum (zeta) transform | inverse is `[[1,0],[−1,1]]` |
| `[[1,1],[1,−1]]` | Walsh–Hadamard | needs subtraction, not bit-sliceable |
| `[[1,1],[1,0]]` | Fibonacci / Zeckendorf-style recurrences | |

Same fold, same `n·N/2` cost, same commutation property.
