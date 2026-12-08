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

;; Test anf-cube
!(test
  ;; The empty cube, that is the constant 𝕋
  (anf-cube 0 (Cons x₁ (Cons x₂ (Cons x₃ Nil))))
  𝕋)

;; A single selected variable stands alone (it is not conjoined to 𝕋)
!(test
  (anf-cube 1 (Cons x₁ (Cons x₂ (Cons x₃ Nil))))
  x₁)
!(test
  (anf-cube 2 (Cons x₁ (Cons x₂ (Cons x₃ Nil))))
  x₂)
!(test
  (anf-cube 4 (Cons x₁ (Cons x₂ (Cons x₃ Nil))))
  x₃)

;; Several selected variables are conjoined in the order of the list
!(test
  (anf-cube 3 (Cons x₁ (Cons x₂ (Cons x₃ Nil))))
  (∧ x₁ x₂))
!(test
  (anf-cube 5 (Cons x₁ (Cons x₂ (Cons x₃ Nil))))
  (∧ x₁ x₃))
!(test
  (anf-cube 6 (Cons x₁ (Cons x₂ (Cons x₃ Nil))))
  (∧ x₂ x₃))
!(test
  (anf-cube 7 (Cons x₁ (Cons x₂ (Cons x₃ Nil))))
  (∧ x₁ (∧ x₂ x₃)))

;; The variables are an argument
!(test
  (anf-cube 7 (Cons f (Cons g (Cons h Nil))))
  (∧ f (∧ g h)))

;; No variable at all
!(test
  (anf-cube 0 Nil)
  𝕋)

;; Test anf-conjoin
;; Conjoining to the empty cube yields the variable alone, and not,
;; say, (∧ x₁ 𝕋) which is not in ANF
!(test
  (anf-conjoin x₁ 𝕋)
  x₁)
!(test
  (anf-conjoin x₃ 𝕋)
  x₃)

;; Conjoining to a non-empty cube prepends the variable to it
!(test
  (anf-conjoin x₁ x₂)
  (∧ x₁ x₂))
!(test
  (anf-conjoin x₂ x₃)
  (∧ x₂ x₃))
!(test
  (anf-conjoin x₁ (∧ x₂ x₃))
  (∧ x₁ (∧ x₂ x₃)))

;; The variable is an argument
!(test
  (anf-conjoin f (∧ g h))
  (∧ f (∧ g h)))

;; Test anf-evens
!(test
  (anf-evens Nil)
  Nil)
!(test
  (anf-evens (Cons a (Cons b Nil)))
  (Cons a Nil))
!(test
  (anf-evens (Cons a (Cons b (Cons c (Cons d Nil)))))
  (Cons a (Cons c Nil)))

;; Test anf-odds
!(test
  (anf-odds Nil)
  Nil)
!(test
  (anf-odds (Cons a (Cons b Nil)))
  (Cons b Nil))
!(test
  (anf-odds (Cons a (Cons b (Cons c (Cons d Nil)))))
  (Cons b (Cons d Nil)))

;; Test anf-mobius

;; Arity 0
!(test
  (anf-mobius
   Nil
   (,
      (Cons 0 Nil)
      (Cons ⊤ Nil)))
  𝕋)

;; Arity 1
!(test
  (anf-mobius
   (Cons x₁ Nil)
   (,
      (Cons 0 (Cons 1 Nil))
      (Cons ⊤ (Cons ⊥ Nil))))
  (⊻ x₁ 𝕋))

;; Arity 2
!(test
  (anf-mobius (Cons x₁ (Cons x₂ Nil)) (, (Cons 0 Nil) (Cons ⊤ Nil)))
  𝕋)
!(test
  (anf-mobius (Cons x₁ (Cons x₂ Nil)) (, (Cons 2 Nil) (Cons ⊤ Nil)))
  x₂)
!(test
  (anf-mobius (Cons x₁ (Cons x₂ Nil)) (, (Cons 0 (Cons 2 Nil)) (Cons ⊤ (Cons ⊥ Nil))))
  (⊻ x₂ 𝕋))
!(test
  (anf-mobius (Cons x₁ (Cons x₂ Nil)) (, (Cons 0 (Cons 2 Nil)) (Cons ⊤ (Cons ⊤ Nil))))
  𝕋)
!(test
  (anf-mobius (Cons x₁ (Cons x₂ Nil)) (, (Cons 1 (Cons 3 Nil)) (Cons ⊤ (Cons ⊤ Nil))))
  x₁)
!(test
  (anf-mobius
   (Cons x₁ (Cons x₂ Nil))
   (, (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
      (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊥ Nil))))))
  (⊻ x₁ 𝕋))
!(test
  (anf-mobius
   (Cons x₁ (Cons x₂ Nil))
   (, (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
      (Cons ⊤ (Cons ⊤ (Cons ⊥ (Cons ⊥ Nil))))))
  (⊻ x₂ 𝕋))
!(test
  (anf-mobius
   (Cons x₁ (Cons x₂ Nil))
   (, (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
      (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ Nil))))))
  (⊻ x₁ (⊻ 𝕋 (∧ x₁ x₂))))
!(test
  (anf-mobius
   (Cons x₁ (Cons x₂ Nil))
   (,
      (Cons 0 (Cons 1 (Cons 2 (Cons 3 Nil))))
      (Cons ⊤ (Cons ⊥ (Cons ⊥ (Cons ⊥ Nil))))))
  (⊻ x₁ (⊻ x₂ (⊻ 𝕋 (∧ x₁ x₂)))))

;; Arity 3
!(test
  (anf-mobius
   (Cons x₁ (Cons x₂ (Cons x₃ Nil)))
   (,
      (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 Nil))))))))
      (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ Nil))))))))))
   (⊻ x₁ (⊻ x₃ (⊻ 𝕋 (⊻ (∧ x₁ x₂) (⊻ (∧ x₁ (∧ x₂ x₃)) (∧ x₂ x₃)))))))
;; The variables are an argument: same truth table, other names
!(test
  (anf-mobius
   (Cons f (Cons g (Cons h Nil)))
   (,
      (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 Nil))))))))
      (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ Nil))))))))))
   (⊻ f (⊻ h (⊻ 𝕋 (⊻ (∧ f g) (⊻ (∧ f (∧ g h)) (∧ g h)))))))

;; Arity 4: the recursion knows nothing about the arity any more.  The
;; function is 1 on the points with three bits set or more.
!(test
  (anf-mobius
   (Cons x₁ (Cons x₂ (Cons x₃ (Cons x₄ Nil))))
   (,
      (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 (Cons 8 (Cons 9 (Cons 10 (Cons 11 (Cons 12 (Cons 13 (Cons 14 (Cons 15 Nil))))))))))))))))
      (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤ (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil))))))))))))))))))
   (⊻ (∧ x₁ (∧ x₂ x₃))
      (⊻ (∧ x₁ (∧ x₂ x₄))
         (⊻ (∧ x₁ (∧ x₂ (∧ x₃ x₄)))
            (⊻ (∧ x₁ (∧ x₃ x₄)) (∧ x₂ (∧ x₃ x₄)))))))
