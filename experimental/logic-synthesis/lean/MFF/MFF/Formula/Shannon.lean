/-
Copyright (c) 2026 MFF contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: MFF contributors
-/
module

public import MFF.Formula.Basic

/-!
# Shannon expansion: every truth table is computed by a formula

This file proves that `∧`, `∨`, `¬` are functionally complete, constructively: for every
truth table `f : TruthTable n` we build a formula `shannon n f` with `Fits f (shannon n f)`.

The construction is Shannon expansion (the syntactic counterpart of a full disjunctive
normal form): split on `x₀`, recurse on the two sub-tables obtained by fixing `x₀ = false`
and `x₀ = true`, and combine the results as `(¬x₀ ∧ φ₀) ∨ (x₀ ∧ φ₁)`.

## Main results

* `MFF.Formula.shannon`: a formula computing a given truth table.
* `MFF.Formula.eval_shannon`: the formula computes the truth table.
* `MFF.synthesize`: the truth table as an inhabitant of `MFF.FittingFormula`.
* `MFF.nonempty_fittingFormula`: `FittingFormula f` is always inhabited.
-/

@[expose] public section

namespace MFF

open Formula

/-- Prepend a value to an assignment, i.e. extend `a : Fin n → Bool` to
`Fin (n + 1) → Bool` by making the new first variable equal to `b`. -/
def cons {n : Nat} (b : Bool) (a : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun i => Fin.cases b a i

@[simp] theorem cons_zero {n : Nat} (b : Bool) (a : Fin n → Bool) : cons b a 0 = b := rfl

@[simp] theorem cons_succ {n : Nat} (b : Bool) (a : Fin n → Bool) (i : Fin n) :
    cons b a i.succ = a i := rfl

/-- Every assignment is its head value prepended to its tail. -/
theorem cons_eta {n : Nat} (a : Fin (n + 1) → Bool) : cons (a 0) (fun i => a i.succ) = a := by
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨k + 1, _⟩ => rfl

/-- **Shannon expansion**: a formula computing the truth table `f`. -/
def shannon : (n : Nat) → TruthTable n → Formula n
  | 0, f => .ofBool (f fun i => i.elim0)
  | Nat.succ n, f =>
      .or (.and (.not (.var 0)) (.rename Fin.succ (shannon n fun a => f (cons false a))))
        (.and (.var 0) (.rename Fin.succ (shannon n fun a => f (cons true a))))

/-- **Correctness of Shannon expansion**: `shannon n f` computes `f`. -/
theorem eval_shannon : ∀ (n : Nat) (f : TruthTable n) (a : Fin n → Bool),
    (shannon n f).eval a = f a
  | 0, f, a => by
      have ha : a = fun i : Fin 0 => i.elim0 := funext fun i => i.elim0
      simp [shannon, ha]
  | Nat.succ n, f, a => by
      cases h : a 0
      · -- the new variable is `false`: evaluate the left branch
        have heta : cons false (fun i => a i.succ) = a := by
          rw [← h]
          exact cons_eta a
        rw [shannon, ← heta]
        simp only [eval_or, eval_and, eval_not, eval_var, eval_rename, cons_zero, cons_succ,
          Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
        exact eval_shannon n (fun a => f (cons false a)) (fun i => a i.succ)
      · -- the new variable is `true`: evaluate the right branch
        have heta : cons true (fun i => a i.succ) = a := by
          rw [← h]
          exact cons_eta a
        rw [shannon, ← heta]
        simp only [eval_or, eval_and, eval_not, eval_var, eval_rename, cons_zero, cons_succ,
          Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or]
        exact eval_shannon n (fun a => f (cons true a)) (fun i => a i.succ)

/-- The canonical formula produced by Shannon expansion. -/
def shannonFormula {n : Nat} (f : TruthTable n) : FittingFormula f :=
  ⟨shannon n f, eval_shannon n f⟩

/-- **Functional completeness of `∧`, `∨`, `¬`**: every truth table is computed by some
formula. -/
theorem nonempty_fittingFormula {n : Nat} (f : TruthTable n) : Nonempty (FittingFormula f) :=
  ⟨shannonFormula f⟩

instance {n : Nat} (f : TruthTable n) : Nonempty (FittingFormula f) :=
  nonempty_fittingFormula f

/-! ## Examples -/

/-- `x₀ ∧ x₁` fits the "and" truth table. -/
def andTwo : FittingFormula (fun a : Fin 2 → Bool => a 0 && a 1) :=
  ⟨.and (.var 0) (.var 1), fun _ => rfl⟩

/-- `(x₀ ∧ ¬x₁) ∨ (¬x₀ ∧ x₁)` fits XOR. -/
def xorTwo : FittingFormula (fun a : Fin 2 → Bool => (a 0 && !a 1) || (!a 0 && a 1)) :=
  ⟨.or (.and (.var 0) (.not (.var 1))) (.and (.not (.var 0)) (.var 1)), fun _ => rfl⟩

/-- The (decidable!) fitting relation lets us verify examples by computation. -/
example : Fits (fun a : Fin 2 → Bool => (a 0 && !a 1) || (!a 0 && a 1))
    (.or (.and (.var 0) (.not (.var 1))) (.and (.not (.var 0)) (.var 1))) := by
  decide

example : ¬ Fits (fun a : Fin 2 → Bool => (a 0 && !a 1) || (!a 0 && a 1))
    (.and (.var 0) (.var 1)) := by
  decide

/-- The type is not a singleton: different formulas may fit the same truth table. -/
def tautOne : FittingFormula (fun _ : Fin 1 → Bool => true) :=
  ⟨.or (.var 0) (.not (.var 0)), fun a => by cases h : a 0 <;> simp [Formula.eval, h]⟩

def tautOne' : FittingFormula (fun _ : Fin 1 → Bool => true) :=
  ⟨.or (.not (.var 0)) (.var 0), fun a => by cases h : a 0 <;> simp [Formula.eval, h]⟩

example : tautOne ≠ tautOne' := by
  intro h
  have h' : tautOne.val = tautOne'.val := congrArg Subtype.val h
  exact absurd h' (by decide)

end MFF
