;; ROBDD-style Shannon combine producing ∧, ∨ and ¬ directly
;; ===========================================================
;;
;; This is the multi-level specialization of the generic Shannon
;; recursion.  There are no ite nodes and no final conversion pass: the
;; combine function itself expands the Shannon step
;;
;;   ite(x, f1, f0) = (x ∧ f1) ∨ (¬x ∧ f0)
;;
;; into ∧, ∨ and ¬, simplifying constants where possible.
;;
;; The recursion is the generic one from shannon.metta:
;;
;;   formula(f) = shannon(variables, outputs, robdd-combine, 𝕋, 𝔽)
;;
;; with
;;
;;   combine(x, f0, f1) = ite(x, f1, f0) expanded to gates.
;;
;; The variable list is the global order: the first variable is tested
;; first, so an @<-ordered variable list gives the standard BDD order.
;;
;; No memoization or unique table is built here.  Repeated cofactors are
;; recomputed, and the result is a multi-level ∧/∨/¬ formula.  A later
;; reasoning layer can add memoization uniformly to shannon.

!(import! &self ./shannon.metta)

;; The Shannon step expanded to ∧/∨/¬.  This is the ROBDD/ITE reduction
;; done inside the combine: if the two branches are equal the test is
;; redundant; otherwise the constant cases are simplified and the
;; general case is the two-level multiplexer formula.
(= (robdd-ite-formula $x $t $e)
   (if (== $t $e)
       $t
       (if (and (== $t 𝕋) (== $e 𝔽))
           $x
           (if (and (== $t 𝔽) (== $e 𝕋))
               (¬ $x)
               (if (== $t 𝕋)
                   (∨ $x $e)
                   (if (== $t 𝔽)
                       (∧ (¬ $x) $e)
                       (if (== $e 𝕋)
                           (∨ (¬ $x) $t)
                           (if (== $e 𝔽)
                               (∧ $x $t)
                               (∨ (∧ $x $t) (∧ (¬ $x) $e))))))))))

;; The combine for the generic recursion.  f0 is the branch x = 0 and
;; f1 the branch x = 1, so the result is ite(x, f1, f0).
(= (robdd-combine $x $f0 $f1)
   (robdd-ite-formula $x $f1 $f0))

;; Public entry point: the multi-level ∧/∨/¬ formula.
(= (robdd $vars (, $indices $outputs))
   (shannon $vars $outputs robdd-combine 𝕋 𝔽))
