# Logic Synthesis of Algebraic Normal Form (ANF)

## Representing truth table as product

### Only search candidates that fit the truth table

In that experiment we attempt to reproduce a form of Inductive Logic
Programming (ILP) such that only candidate solutions that would be
able to fit the target truth table are searched in the first place.
It does not work as intended, as explained below.

The files of interest are [anf-prod.metta](anf-prod.metta) and
[test-anf-prof.metta](test-anf-prod.metta).  Within the query the
target truth table looks like

```
(: $prf (, (≗ $pred 0 ⊤)
        (, (≗ $pred 1 ⊤)
        (, (≗ $pred 2 ⊤)
           (≗ $pred 3 ⊥)))))
```

At first the backward chainer will split in half the search space by
only considering candidate solutions that outputs `⊤` at `0`, but due
to how depth first search runs in the backward chainer it will
immediately explore all possible paths leading to candidate solutions
outputting `⊤` at `0` instead of progressively pruning the search
space by testing candidate solutions against the other input/output
pairs.  Due to that, even though they are only 16 candidates, since
ANF is canonical, the number of backward chainer calls rapidely
explodes.

See the table below:

| Full | Tabling | `trace!` calls | Wall time | Tests |
|---|---|---|---|---|
| disabled | enabled | 843 | 0.65 s | 16 ✅ / 0 ❌ |
| disabled | disabled | 432,430 | 5.20 s | 16 ✅ / 0 ❌ |
| enabled | enabled | 844 | 0.70 s | 16 ✅ / 0 ❌ |
| enabled | disabled | 1,641,628 | 17.96 s | 16 ✅ / 0 ❌ |

The number of `trace!` calls directly indicates the number of backward
chainer calls.  `Full` records whether `cebl`/`cebr` fully determine
the conjunction (i.e.  ground both operands of `(∧ $f $g)`):
`disabled` for the current code.  Leaving one `$f` or `$g`
undetermined makes checking for ANF more costly and lets go through
more candidates that would not end up in ANF in the end.  However it
is still cheaper to leave them undetermined because it saves the
backward chainer from deeping the search into one extra premise within
`cebl` and `cebr`.

In that test the maximum difficulty is binary synthesis.

### Prebuild the candidates before fitting the truth table

In that experiment, since the candidate space is very small, due to
being represented in ANF, the backward chainer first build the set of
candidates, then confront them to the target truth table.

The files of interest are
[anf-prod-prebuild.metta](anf-prod-prebuild.metta) and
[test-anf-prod-prebuild.metta](test-anf-prod-prebuild.metta).

All the ANF check is moved to a unary parameterized type `ANF`.  Now
the query looks like

```
(: $prf (, (ANF $pred)
        (, (≗ $pred 0 ⊤)
        (, (≗ $pred 1 ⊤)
        (, (≗ $pred 2 ⊤)
           (≗ $pred 3 ⊥))))))
```

For a maximum difficulty of binary synthesis we get the following
results:

| Tabling | `trace!` calls | Wall time | Tests |
|---|---|---|---|
| enabled | 623 | 0.73 s | 16 ✅ / 0 ❌ |
| disabled | 13,919 | 0.87 s | 16 ✅ / 0 ❌ |

which in terms of number of backward chainer calls is considerably
better than [test-anf-prod.metta](test-anf-prod.metta).

For a maximum difficulty of ternary synthesis we get the following
results:

| Tabling | `trace!` calls | Wall time | Tests |
|---|---|---|---|
| enabled | 1,941 | 0.79 s | 17 ✅ / 0 ❌ |
| disabled | 162,634 | 2.54 s | 17 ✅ / 0 ❌ |
| enabled | 0 | 0.66 s | 17 ✅ / 0 ❌ |
| disabled | 0 | 1.02 s | 17 ✅ / 0 ❌ |

To see how far we can go we create an even parity problem synthesis
parameterized by the number of input features.  At 4 features, the
search space of candidates in ANF is only 4096, but at 5 features it
climbs to 4294967296 which is intractable.  Results of running
[test-anf-prod-prebuild-parity.metta](test-anf-prod-prebuild-parity.metta)
precisely indicate that:

| N | Result | Wall time |
|---|---|---|
| 1 | (⊻ f1 𝕋) | 0.6 |
| 2 | (⊻ f1 (⊻ f2 𝕋)) | 0.6 |
| 3 | (⊻ f1 (⊻ f2 (⊻ f3 𝕋))) | 0.7s |
| 4 | (⊻ f1 (⊻ f2 (⊻ f3 (⊻ f4 𝕋)))) | 3.9s |
| 5 | Memory Error | 294.3s |

## Representing truth table as map

Instead of one `(≗ $pred x y)` atom per data point, the whole truth
table is a single atom `(≗ map $pred $xs $ys)`, and the backward
chainer reasons about that atom directly.  `map` is only a label, not a
function: it holds the two lists under one head so that a premise can
be handed a *partially determined* output list.  For

```
(≗ map (∧ $f $g) $xs $ys)
```

the first premise only needs its outputs to be `⊤` where the target is
`⊤`, and the second is then pinned to `⊥` wherever the first is `⊤`;
everything else is left a variable.  So each level of the search prunes
on the outputs it already knows, rather than enumerating candidates and
confronting them to the truth table afterwards.

1. [anf-map.metta](anf-map.metta) — `bc`, the backward chainer (size and
   depth budget, returns the remaining budget) with rules `ce`
   (conjunction) and `ee` (exclusive disjunction); the six list
   rewritings behind them: `co2i1`/`co2i2` (conjunction output→input),
   `eo2i1`/`eo2i2` (exclusive output→input), `ci2o`/`ei2o`
   (input→output).  ANF well-formedness is checked for free, outside
   the budget.
2. [test-anf-map.metta](test-anf-map.metta) — unit tests for the six
   rewritings, then nullary, unary and binary synthesis.  18 tests,
   0.6 s.
3. [test-anf-map-parity.metta](test-anf-map-parity.metta) — benchmark:
   the parity bit of the `N` features (`N` cubes in the answer).
   Driven by `(N)` and `SIZE`/`DEPTH`, prints the ANF found.
4. [test-anf-map-disjunction.metta](test-anf-map-disjunction.metta) —
   benchmark: the disjunction of the `N` features (`2^N − 1` cubes).
   Driven by `(N)` and `SIZE`/`DEPTH`, prints the ANF found.
5. [test-anf-map-majority.metta](test-anf-map-majority.metta) —
   benchmark: the majority of the `N` features.  Driven by `(N)` and
   `SIZE`/`DEPTH`, prints the ANF found.
6. [test-anf-map-multiplex.metta](test-anf-map-multiplex.metta) —
   benchmark: a `2^N`-to-1 multiplexer, that is `N` address bits and
   `2^N` data wires.  Driven by `(N)` and `SIZE`/`DEPTH`, prints the
   ANF found.

| Benchmark | `N` | Wall time | Answer |
|---|---|---|---|
| parity | 4 | 0.8 s | `(⊻ f1 (⊻ f2 (⊻ f3 (⊻ f4 𝕋))))` |
| disjunction | 3 | 1.1 s | 7 cubes |
| majority | 4 | 13 s | 5 cubes |
| multiplex | 1 | 0.8 s | `(⊻ f2 (⊻ (∧ f1 f2) (∧ f1 f3)))` |

Take-aways:

- Unlike the previous section, tabling is essential here: multiplex at
  `N=1` does not finish in a minute without `lib_tabling` and takes
  under a second with it.
- Even though it is much faster than [anf-prod.metta](anf-prod.metta)
  it is still much slower than the optimal algorithm, the Möbius
  transform, see below.
