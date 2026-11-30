;; Unit tests for anf-mobius.metta

;; Test anf-concat
!(test
  (anf-concat ε ε)
  𝔽)
!(test
  (anf-concat 𝕋 ε)
  𝕋)
!(test
  (anf-concat ε x₁)
  x₁)
!(test
  (anf-concat 𝕋 x₁)
  (⊻ x₁ 𝕋))
!(test
  (anf-concat (∧ x₁ x₂) (∧ x₂ x₃))
  (⊻ (∧ x₁ x₂) (∧ x₂ x₃)))
!(test
  (anf-concat (∧ x₂ x₃) (∧ x₁ x₂))
  (⊻ (∧ x₁ x₂) (∧ x₂ x₃)))
!(test
  (anf-concat x₁ (⊻ (∧ x₁ x₂) (∧ x₂ x₃)))
  (⊻ x₁ (⊻ (∧ x₁ x₂) (∧ x₂ x₃))))
!(test
  (anf-concat (⊻ x₃ (∧ x₁ x₂)) (⊻ x₁ (∧ x₂ x₃)))
  (⊻ x₁ (⊻ x₂ (⊻ (∧ x₁ x₂) (∧ x₂ x₃)))))
