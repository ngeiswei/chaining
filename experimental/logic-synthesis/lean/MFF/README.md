# MFF

Boolean formulas, truth tables, and the type of formulas fitting a given truth table.

Given `n : Nat` Boolean variables `x₀, …, xₙ₋₁` and a truth table
`f : (Fin n → Bool) → Bool`, this library defines a type

```lean
MFF.FittingFormula f      -- definitionally: { φ : Formula n // Fits f φ }
```

whose inhabitants are exactly the `∧`, `∨`, `¬`-formulas that compute `f`. It also proves
(functionally complete) that this type is always inhabited, by an explicit Shannon expansion.

## Main definitions

| Name | Type |
| --- | --- |
| `MFF.Formula n` | `Type` — formulas over `n` variables: `var`, `top`, `bot`, `not`, `and`, `or` |
| `MFF.Formula.eval a φ` | `Bool` — truth-table semantics under the assignment `a` |
| `MFF.Formula.rename σ φ` | `Formula m` — reindex the variables along `σ : Fin n → Fin m` |
| `MFF.Formula.size φ` | `Nat` — number of leaves and connectives |
| `MFF.TruthTable n` | `Type` — `(Fin n → Bool) → Bool`, i.e. a Boolean function of `n` arguments |
| `MFF.Fits f φ` | `Prop` — `∀ a, φ.eval a = f a` |
| `MFF.FittingFormula f` | `Type` — the formulas fitting `f` |
| `MFF.Formula.shannon n f` | `Formula n` — Shannon-expansion formula computing `f` |
| `MFF.Formula.shannonFormula f` | `FittingFormula f` — the canonical inhabitant |
| `MFF.nonempty_fittingFormula f` | `Nonempty (FittingFormula f)` |

## Main results

* `MFF.Formula.eval_shannon : ∀ n f a, (shannon n f).eval a = f a` — correctness of the
  construction (`∧`, `∨`, `¬` are functionally complete).
* `MFF.nonempty_fittingFormula` — every truth table is realised by a formula, hence
  `FittingFormula f` is always inhabited (`Nonempty` is an instance).
* `MFF.fits_iff`, `MFF.FittingFormula.eval_eq`, `MFF.FittingFormula.ext`.
* `MFF.instDecidableFits` — `Fits f φ` is decidable, so small examples can be checked with
  `decide`/`#eval`.

## Notation

Enable the formula notation with

```lean
open scoped MFF
```

| Notation | Meaning |
| --- | --- |
| `⊤` | `Formula.top` (via a `Top` instance) |
| `⊥` | `Formula.bot` (via a `Bot` instance) |
| `¬φ` | `Formula.not φ` |
| `φ ∧ ψ` | `Formula.and φ ψ` |
| `φ ∨ ψ` | `Formula.or φ ψ` |

The notation is *scoped*, so it does not leak into files that do not `open scoped MFF`.
Because Lean disambiguates overloaded notation using the expected type, the usual `Prop`
connectives keep working in the same file:

```lean
open MFF Formula
open scoped MFF

example (φ ψ : Formula 2) : Formula 2 := φ ∧ ¬ψ ∨ ψ   -- formula connectives
example (p q : Prop) : Prop := p ∧ ¬q ∨ q             -- Prop connectives
example (f : TruthTable 1) (φ ψ : Formula 1) : Prop := Fits f (φ ∧ ψ)  -- both, as needed
```

(The constructors keep their names, `Formula.and`, `Formula.or`, …. Lean only allows
symbol names when quoted, e.g. `Formula.«∧»`, and such a name still has to be applied
prefix-wise (`Formula.«∧» φ ψ`); notation is the standard way to write `φ ∧ ψ`.)

## Example

```lean
import MFF

open MFF Formula
open scoped MFF

def xorTable : TruthTable 2 := fun a => (a 0 && !a 1) || (!a 0 && a 1)

-- hand-written witness
def xorFormula : FittingFormula xorTable :=
  ⟨var 0 ∧ ¬var 1 ∨ ¬var 0 ∧ var 1, fun _ => rfl⟩

-- machine-generated witness
#eval (shannonFormula xorTable).val

-- check a candidate
#eval decide (Fits xorTable (var 0 ∧ ¬var 1 ∨ ¬var 0 ∧ var 1))  -- true
#eval decide (Fits xorTable (var 0 ∧ var 1))                     -- false
```

The axioms used by the main theorems are only `propext` and `Quot.sound`
(check with `#print axioms MFF.nonempty_fittingFormula`).

## Trying it out (new to Lean)

There is a ready-made scratch file `Demo.lean` at the root of this project: open it,
change things, and re-check it.

### In a terminal

```bash
cd experimental/logic-synthesis/lean/MFF
lake build                 # builds the library (Mathlib is already built here)
lake env lean Demo.lean    # checks a file and prints the #eval output
```

`lake env lean <file>` is the important part: it checks `<file>` with the library's
search path, so `import MFF` works. A bare `lean Demo.lean` does **not** know about `MFF`.

`#eval e` must sit at the top level of a file (not inside a `by ...` proof) and prints the
value of `e` while the file is checked. `#check e` prints a type; `#print axioms name`
prints which axioms a theorem uses.

Scratch files placed *outside* the `MFF/` folder (such as `Demo.lean`) are not part of the
library, so `lake build` does not compile them — only `lake env lean` (or the editor) does.
Files inside `MFF/` are compiled by `lake build`, and their `#eval`s run at build time.

### In VS Code

1. Install the “Lean 4” extension.
2. Open the folder `experimental/logic-synthesis/lean/MFF` (the one containing
   `lakefile.toml`), not a parent folder: the extension uses it to find the project.
3. Open `Demo.lean`. After the project finishes building, results of `#eval`/`#check`
   appear in the “Lean 4: Infoview” panel (Messages tab); errors/warnings appear in the
   InfoView and the Problems panel.
4. Edit and save: the file is re-checked automatically. Hovering a name shows its type;
   `Ctrl+click`/`F12` jumps to its definition.

## Design notes

* **Truth tables are functions.** A literal table is a vector `Fin (2 ^ n) → Bool`; the
  function presentation `(Fin n → Bool) → Bool` needs no decoding of indices into
  assignments, and gives the finite-type structure of the domain for free. The vector
  presentation can be transported along any `Fintype.equivFin` if needed.
* **Constants are included.** `top`/`bot` are needed for `n = 0` (there are no variables to
  build them from) and make the Shannon construction total. If one insists on formulas
  containing only `∧`, `∨`, `¬`, they can be eliminated for `n ≥ 1`
  (`x₀ ∨ ¬x₀`, `x₀ ∧ ¬x₀`); this is not needed for the results above.
* **The type is not a singleton.** Many formulas fit the same truth table, e.g.
  `x₀ ∨ ¬x₀` and `¬x₀ ∨ x₀` both fit `fun _ => true`; a canonical inhabitant is provided
  by `shannonFormula`, but it is not claimed to be unique or minimal.
* `Fits` is a plain `def`, so `Decidable` is provided explicitly through
  `inferInstanceAs` on the unfolded `∀ a, …` form.
* `FittingFormula f` coerces to `Formula n` via `CoeOut` (a `Coe` instance is rejected by
  Lean since `f` would occur in the semi-out-parameter position).

## Possible next steps

* Restrict to CNF/DNF/NNF-shaped formulas:
  `{φ // Fits f φ ∧ IsDNF φ}`, with uniqueness/canonicity proofs.
* Minimal formula synthesis: `{φ // Fits f φ ∧ ∀ ψ, Fits f ψ → size φ ≤ size ψ}`.
* The quotient `Formula n ⧸ (fun φ ψ => ∀ a, φ.eval a = ψ.eval a)` is equivalent to
  `TruthTable n`; `FittingFormula f` is the fibre of `eval` over `f`.
* Support variable names (an arbitrary `[Fintype α]` variable type) instead of `Fin n`.

## Build

```bash
lake build
```
