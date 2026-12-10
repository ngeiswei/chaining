;; Test anf-mobius-bc.metta

;; Import anf-mobius-bc.metta
!(import! &self ./anf-mobius-bc.metta)

;;;;;;;;;;;;;
;; Test bc ;;
;;;;;;;;;;;;;

;; Create axiom base with evaluation over all positive binary cubes
!(bind &ab (new-space))
!(add-atom &ab (: c₁₀₀ (≗ x₀ 0 ⊥)))
!(add-atom &ab (: c₁₀₁ (≗ x₀ 1 ⊤)))
!(add-atom &ab (: c₁₀₂ (≗ x₀ 2 ⊥)))
!(add-atom &ab (: c₁₀₃ (≗ x₀ 3 ⊤)))
!(add-atom &ab (: c₀₁₀ (≗ x₁ 0 ⊥)))
!(add-atom &ab (: c₀₁₁ (≗ x₁ 1 ⊥)))
!(add-atom &ab (: c₀₁₂ (≗ x₁ 2 ⊤)))
!(add-atom &ab (: c₀₁₃ (≗ x₁ 3 ⊤)))
!(add-atom &ab (: c₁₁₀ (≗ (∧ x₀ x₁) 0 ⊥)))
!(add-atom &ab (: c₁₁₁ (≗ (∧ x₀ x₁) 1 ⊥)))
!(add-atom &ab (: c₁₁₂ (≗ (∧ x₀ x₁) 2 ⊥)))
!(add-atom &ab (: c₁₁₃ (≗ (∧ x₀ x₁) 3 ⊤)))

;; Test bc base cases
!(test
  (bc &ab (MkBudget 1 1) (: $prf (≗ 𝔽 0 ⊥)))
  (, (MkBudget 0 0) (: feb (≗ 𝔽 0 ⊥))))
!(test
  (bc &ab (MkBudget 1 1) (: $prf (≗ 𝕋 0 ⊤)))
  (, (MkBudget 0 0) (: tet (≗ 𝕋 0 ⊤))))
!(test
  (bc &ab (MkBudget 1 1) (: $prf (≗ map $f Nil Nil)))
  (, (MkBudget 0 0) (: aen (≗ map $f Nil Nil))))
!(test
  (bc &ab (MkBudget 1 1) (: $prf (≗ (∧ $f $g) 0 ⊥)))
  (, (MkBudget 0 0) (: c₁₁₀ (≗ (∧ x₀ x₁) 0 ⊥))))

;; Test simple bc recursive steps
!(test
  (bc &ab
      (MkBudget 9 5)
      (: $prf (≗ map
                 $f
                 (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
                 (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊥ Nil)))))))
  (, (MkBudget 0 0)
     (: (rio feb (rio feb (rio feb (rio feb aen))))
        (≗ map
           𝔽
           (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
           (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊥ Nil))))))))
!(test
  (bc &ab
      (MkBudget 9 5)
      (: $prf (≗ map
                 $f
                 (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
                 (Cons ⊤ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil)))))))
  (, (MkBudget 0 0)
     (: (rio tet (rio tet (rio tet (rio tet aen))))
        (≗ map
           𝕋
           (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
           (Cons ⊤ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil))))))))
!(test
  (bc &ab
      (MkBudget 9 5)
      (: $prf (≗ map
                 $f
                 (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
                 (Cons ⊥ (Cons ⊤ (Cons ⊥ (Cons ⊤ Nil)))))))
  (, (MkBudget 0 0)
     (: (rio c₁₀₀ (rio c₁₀₁ (rio c₁₀₂ (rio c₁₀₃ aen))))
        (≗ map
           x₀
           (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
           (Cons ⊥ (Cons ⊤ (Cons ⊥ (Cons ⊤ Nil))))))))
!(test
  (bc &ab
      (MkBudget 9 5)
      (: $prf (≗ map
                 $f
                 (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
                 (Cons ⊥ (Cons ⊥ (Cons ⊤ (Cons ⊤ Nil)))))))
  (, (MkBudget 0 0)
     (: (rio c₀₁₀ (rio c₀₁₁ (rio c₀₁₂ (rio c₀₁₃ aen))))
        (≗ map
           x₁
           (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
           (Cons ⊥ (Cons ⊥ (Cons ⊤ (Cons ⊤ Nil))))))))
!(test
  (bc &ab
      (MkBudget 9 5)
      (: $prf (≗ map
                 $f
                 (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
                 (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤ Nil)))))))
  (, (MkBudget 0 0)
     (: (rio c₁₁₀ (rio c₁₁₁ (rio c₁₁₂ (rio c₁₁₃ aen))))
        (≗ map
           (∧ x₀ x₁)
           (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
           (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤ Nil))))))))

;; Test complex bc recursive steps
!(test
  (bc &ab
      (MkBudget 11 4)
      (: $prf (≗ map
                 $pred
                 (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
                 (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊥ Nil)))))))
  (, (MkBudget 0 0)
     (: (rel (rio c₁₀₁ (rio c₁₀₃ aen)) (rio tet (rio tet aen)))
        (≗ map
           (⊻ x₀ 𝕋)
           (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
           (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊥ Nil))))))))
;; NEXT: find out why it does not find the answer
!(bc &ab
     (MkBudget 20 10)
     (: $prf (≗ map
                (⊻ x₀ 𝕋)
                (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
                (Cons ⊤ (Cons ⊤ (Cons ⊥ (Cons ⊥ Nil)))))))
;; NEXT: find out why find a proof for something that is obviously wrong
!(bc &ab
     (MkBudget 20 10)
     (: $prf (≗ map
                (⊻ 𝕋 𝕋)
                (Cons 0 (Cons 2 Nil))
                (Cons ⊤ (Cons ⊥ Nil)))))
;; NEXT: also unsound
;; !(bc &ab
;;      (MkBudget 20 10)
;;      (: $prf (≗ map
;;                 (⊻ 𝔽 (⊻ 𝕋 𝕋))
;;                 (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
;;                 (Cons ⊤ (Cons ⊤ (Cons ⊥ (Cons ⊥ Nil)))))))
;; !(bc &ab
;;      (MkBudget 20 10)
;;      (: $prf (≗ map
;;                 (⊻ x₀ (⊻ x₁ 𝕋))
;;                 (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
;;                 (Cons ⊤ (Cons ⊥ (Cons ⊥ (Cons ⊤ Nil)))))))
;; ;; NEXT: come up with a simpler example (with a truth table that is
;; ;; represented by a simpler formula in ANF.
;; !(bc &ab
;;      (MkBudget 20 10)
;;      (: $prf (≗ map
;;                 (⊻ $f $g)
;;                 (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
;;                 (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ Nil)))))))
