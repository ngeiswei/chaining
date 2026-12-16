/-
Copyright (c) 2026 MFF contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MFF contributors
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Notation

/-!
# Boolean formulas and the truth tables they compute

Fix `n : Nat` Boolean variables `x₀, …, xₙ₋₁`. This file defines

* `MFF.Formula n` : Boolean formulas in those variables, built from `∧`, `∨`, `¬`
  (and the two constants `⊤`, `⊥`);
* `MFF.Formula.eval` : the Boolean value of a formula under an assignment `Fin n → Bool`;
* `MFF.TruthTable n` : a truth table on `n` variables, i.e. the Boolean function
  `(Fin n → Bool) → Bool` it describes;
* `MFF.Fits f φ` : the proposition that the formula `φ` computes `f`;
* `MFF.FittingFormula f` : **the type whose inhabitants are exactly the formulas fitting `f`**.

The construction of an inhabitant of `FittingFormula f` from a truth table `f`
(i.e. the fact that `∧`, `∨`, `¬` are functionally complete) is in
`MFF.Formula.Shannon`.

## Main definitions

* `MFF.Formula`: syntax of Boolean formulas over `n` variables.
* `MFF.Formula.eval`: truth-table semantics.
* `MFF.TruthTable`: the type of truth tables on `n` variables.
* `MFF.Fits`: correctness of a formula with respect to a truth table.
* `MFF.FittingFormula`: formulas fitting a given truth table.
-/

@[expose] public section

namespace MFF

/-- Boolean formulas in the variables `x₀, …, xₙ₋₁`, built with `∧`, `∨`, `¬`.

The constants `⊤`/`⊥` are included: they are needed for `n = 0`, and they make the
Shannon construction in `MFF.Formula.Shannon` total (otherwise one would have to
derive constants from a variable, which is impossible when `n = 0`). -/
inductive Formula (n : Nat) : Type where
  /-- The variable `xᵢ`. -/
  | var : Fin n → Formula n
  /-- The constant `⊤` (true). -/
  | top : Formula n
  /-- The constant `⊥` (false). -/
  | bot : Formula n
  /-- Negation `¬φ`. -/
  | not : Formula n → Formula n
  /-- Conjunction `φ ∧ ψ`. -/
  | and : Formula n → Formula n → Formula n
  /-- Disjunction `φ ∨ ψ`. -/
  | or : Formula n → Formula n → Formula n
  deriving DecidableEq, Repr

namespace Formula

variable {n m : Nat}

/-- Truth-table semantics: the value of `φ` under the assignment `a`. -/
def eval (a : Fin n → Bool) : Formula n → Bool
  | var i => a i
  | top => true
  | bot => false
  | not φ => !(eval a φ)
  | and φ ψ => eval a φ && eval a ψ
  | or φ ψ => eval a φ || eval a ψ

@[simp] theorem eval_var (a : Fin n → Bool) (i : Fin n) : (var i).eval a = a i := rfl

@[simp] theorem eval_top (a : Fin n → Bool) : (top : Formula n).eval a = true := rfl

@[simp] theorem eval_bot (a : Fin n → Bool) : (bot : Formula n).eval a = false := rfl

@[simp] theorem eval_not (a : Fin n → Bool) (φ : Formula n) : (not φ).eval a = !φ.eval a :=
  rfl

@[simp] theorem eval_and (a : Fin n → Bool) (φ ψ : Formula n) :
    (and φ ψ).eval a = (φ.eval a && ψ.eval a) := rfl

@[simp] theorem eval_or (a : Fin n → Bool) (φ ψ : Formula n) :
    (or φ ψ).eval a = (φ.eval a || ψ.eval a) := rfl

/-- The constant formula with value `b`. -/
def ofBool : Bool → Formula n
  | true => top
  | false => bot

@[simp] theorem eval_ofBool (a : Fin n → Bool) (b : Bool) : (ofBool b).eval a = b := by
  cases b <;> rfl

/-- The size of a formula: the number of leaves and connectives. -/
def size : Formula n → Nat
  | var _ => 1
  | top => 1
  | bot => 1
  | not φ => size φ + 1
  | and φ ψ => size φ + size ψ + 1
  | or φ ψ => size φ + size ψ + 1

/-- Reindex the variables of a formula along `σ : Fin n → Fin m`. -/
def rename (σ : Fin n → Fin m) : Formula n → Formula m
  | var i => var (σ i)
  | top => top
  | bot => bot
  | not φ => not (rename σ φ)
  | and φ ψ => and (rename σ φ) (rename σ ψ)
  | or φ ψ => or (rename σ φ) (rename σ ψ)

@[simp] theorem eval_rename (σ : Fin n → Fin m) (φ : Formula n) (a : Fin m → Bool) :
    (rename σ φ).eval a = φ.eval fun i => a (σ i) := by
  induction φ with
  | var i => rfl
  | top => rfl
  | bot => rfl
  | not φ ih => simp [rename, ih]
  | and φ ψ ih₁ ih₂ => simp [rename, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [rename, ih₁, ih₂]

end Formula

/-! ### Notation and constants

`⊤` and `⊥` are available through the standard `Top`/`Bot` notation (which is why the
instances below are registered), and `¬`, `∧`, `∨` are provided as scoped notation.
The notation is *scoped*, so it only applies after `open scoped MFF`. Because Lean
disambiguates overloaded notation using the expected type, the usual `Prop` connectives
`¬`, `∧`, `∨` keep working in the same file, including inside statements such as
`Fits f (φ ∧ ψ)` and `¬ Fits f φ`. -/

instance {n : Nat} : Top (Formula n) := ⟨.top⟩

instance {n : Nat} : Bot (Formula n) := ⟨.bot⟩

section Notation

open Formula

/-- Negation: `¬φ` is `Formula.not φ`. -/
scoped prefix:40 "¬" => Formula.not

/-- Conjunction: `φ ∧ ψ` is `Formula.and φ ψ`. -/
scoped infixr:35 " ∧ " => Formula.and

/-- Disjunction: `φ ∨ ψ` is `Formula.or φ ψ`. -/
scoped infixr:30 " ∨ " => Formula.or

end Notation

/-- A truth table on `n` Boolean variables: the Boolean function `f` it describes.

The "literal table" presentation `Fin (2 ^ n) → Bool` is equivalent to this one, via the
usual decoding of a number into an assignment; the function presentation needs no decoding
and gives the finite-type structure of the domain for free. -/
abbrev TruthTable (n : Nat) : Type := (Fin n → Bool) → Bool

/-- `Fits f φ` says: the formula `φ` computes exactly the Boolean function `f`,
i.e. its truth table is `f`. -/
def Fits {n : Nat} (f : TruthTable n) (φ : Formula n) : Prop :=
  ∀ a : Fin n → Bool, φ.eval a = f a

@[simp] theorem fits_iff {n : Nat} {f : TruthTable n} {φ : Formula n} :
    Fits f φ ↔ ∀ a : Fin n → Bool, φ.eval a = f a := Iff.rfl

/-- **The type of formulas fitting a given truth table.** Its inhabitants are exactly the
`∧,∨,¬`-formulas that compute `f`. -/
def FittingFormula {n : Nat} (f : TruthTable n) : Type :=
  { φ : Formula n // Fits f φ }

namespace FittingFormula

variable {n : Nat} {f : TruthTable n}

instance : CoeOut (FittingFormula f) (Formula n) := ⟨Subtype.val⟩

/-- The underlying formula. -/
def formula (x : FittingFormula f) : Formula n := x.val

/-- The correctness proof of an inhabitant. -/
theorem fits (x : FittingFormula f) : Fits f x.val := x.property

/-- The defining property of an inhabitant, pointwise. -/
theorem eval_eq (x : FittingFormula f) (a : Fin n → Bool) : x.val.eval a = f a :=
  x.property a

/-- Proof irrelevance: inhabitants with the same formula are equal. -/
theorem ext {x y : FittingFormula f} (h : x.val = y.val) : x = y := Subtype.ext h

end FittingFormula

/-- `Fits` is decidable: it is a `∀` over the finite type `Fin n → Bool` of equalities.

(`Fits` is deliberately a plain `def`, so instance search does not unfold it; hence the
explicit `inferInstanceAs` on the unfolded form.) -/
instance instDecidableFits {n : Nat} (f : TruthTable n) (φ : Formula n) :
    Decidable (Fits f φ) :=
  inferInstanceAs (Decidable (∀ a : Fin n → Bool, φ.eval a = f a))

end MFF
