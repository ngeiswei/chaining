/-
Scratch/demo file — **not** part of the library, just for playing with it.

From this folder, run:

    lake env lean Demo.lean

or open this folder in VS Code with the "Lean 4" extension installed and open this file:
results of `#eval` / `#check` / `#print` show up in the "Lean 4: Infoview" panel.
-/
import MFF

open MFF Formula
open scoped MFF   -- enables the formula notation ¬, ∧, ∨

/-! ## A truth table

A truth table on two variables is just the Boolean function it describes. -/

/-- XOR on two variables. -/
def xorTable : TruthTable 2 := fun a => (a 0 && !a 1) || (!a 0 && a 1)

/-! ## A hand-written formula, with its correctness proof

`FittingFormula xorTable` is "the type of formulas that compute `xorTable`", so a term of
that type is a formula together with a proof that it fits. `fun _ => rfl` works because
both sides reduce to the same Boolean expression. -/

def xorFormula : FittingFormula xorTable :=
  ⟨var 0 ∧ ¬var 1 ∨ ¬var 0 ∧ var 1, fun _ => rfl⟩

-- The underlying formula:
#eval xorFormula.val
#check xorFormula.property

/-! ## `#eval`: evaluate an expression

`#eval e` runs Lean's interpreter on `e` while checking the file and prints the result.
It must be at the top level of the file — never inside a `by ...` proof.
`Fits` is decidable, so `decide` turns the proposition into a `Bool`. -/

#eval decide (Fits xorTable (var 0 ∧ ¬var 1 ∨ ¬var 0 ∧ var 1))  -- true
#eval decide (Fits xorTable (var 0 ∧ var 1))                     -- false
#eval (shannonFormula xorTable).val.size                        -- 22

-- Try changing `∧` to `∨` in the first `#eval` above and re-run the file:
-- it prints `false`, since `x₀ ∨ x₁` is not XOR.

/-! ## `#check` prints a type, `#print` prints a definition/axioms -/

#check (fun (φ : Formula 2) => φ ∧ ⊤)
#print axioms nonempty_fittingFormula

/-! ## Proving instead of evaluating

`by decide` proves a decidable goal by computation; `by rfl` works when the two sides are
definitionally equal. -/

example : Fits xorTable (var 0 ∧ ¬var 1 ∨ ¬var 0 ∧ var 1) := by decide
example (a : Fin 2 → Bool) : xorFormula.val.eval a = xorTable a :=
  xorFormula.property a

example : Formula 2 := (var 0) ∨ (⊥ ∧ ¬var 0)
