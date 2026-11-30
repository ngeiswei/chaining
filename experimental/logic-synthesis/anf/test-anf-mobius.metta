;; Unit tests for anf-mobius.metta

;; Import anf-mobius.metta
!(import! &self ./anf-mobius.metta)

;; Test anf-concat
!(test
  (anf-concat 𝔽 𝔽)
  𝔽)
!(test
  (anf-concat 𝕋 𝔽)
  𝕋)
!(test
  (anf-concat 𝔽 x₁)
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
  (⊻ x₁ (⊻ x₃ (⊻ (∧ x₁ x₂) (∧ x₂ x₃)))))

;; Test anf-mobius
!(test
  (anf-mobius
   (≗ map
      (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 Nil))))))))
      (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ Nil))))))))))
   (⊻ x₁ (⊻ x₃ (⊻ 𝕋 (⊻ (∧ x₁ x₂) (⊻ (∧ x₂ x₃) (∧ x₁ (∧ x₂ x₃))))))))
