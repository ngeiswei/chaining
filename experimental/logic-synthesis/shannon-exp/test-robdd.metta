;; Tests for robdd.metta
;; =====================
;;
;; Run from this directory with
;;
;;   sh ~/Work/TrueAGI/PeTTa/run.sh ./test-robdd.metta
;;
;; robdd.metta is the multi-level specialization of the generic Shannon
;; recursion.  Its combine expands the Shannon step directly into
;; ∧/∨/¬, so no ite node exists at any point.
;;
;; Checks:
;;   - the combine / ite-expansion rules;
;;   - exact small formulas;
;;   - every Boolean function of arity 0..3: the formula matches the
;;     truth table and contains no ite;
;;   - a few larger functions (parity, majority, disjunction).

!(import! &self ./robdd.metta)
!(import! &self ./test-robdd-utils.metta)

;; The ite expansion used inside the combine
;; -----------------------------------------
!(test (robdd-ite-formula x 𝕋 𝔽) x)
!(test (robdd-ite-formula x 𝔽 𝕋) (¬ x))
!(test (robdd-ite-formula x y y) y)
!(test (robdd-ite-formula x y 𝔽) (∧ x y))
!(test (robdd-ite-formula x 𝔽 y) (∧ (¬ x) y))
!(test (robdd-ite-formula x y 𝕋) (∨ (¬ x) y))
!(test (robdd-ite-formula x 𝕋 y) (∨ x y))
!(test (robdd-ite-formula x y z)
       (∨ (∧ x y) (∧ (¬ x) z)))
!(test (robdd-ite-formula x 𝕋 𝕋) 𝕋)
!(test (robdd-ite-formula x 𝔽 𝔽) 𝔽)

;; The combine: ite(x, f1, f0)
;; ---------------------------
!(test (robdd-combine x 𝔽 𝔽) 𝔽)
!(test (robdd-combine x 𝕋 𝕋) 𝕋)
!(test (robdd-combine x 𝔽 𝕋) x)
!(test (robdd-combine x 𝕋 𝔽) (¬ x))
!(test (robdd-combine x 𝔽 y) (∧ x y))
!(test (robdd-combine x y 𝔽) (∧ (¬ x) y))
!(test (robdd-combine x 𝕋 y) (∨ (¬ x) y))
!(test (robdd-combine x y 𝕋) (∨ x y))

;; Exact small formulas
;; --------------------
(= (robdd-test-vars1) (Cons x1 Nil))
(= (robdd-test-vars2) (Cons x1 (Cons x2 Nil)))

!(test (robdd (robdd-test-vars1) (, Nil (Cons ⊤ (Cons ⊤ Nil)))) 𝕋)
!(test (robdd (robdd-test-vars1) (, Nil (Cons ⊥ (Cons ⊥ Nil)))) 𝔽)

;; ¬x1 and x1.
!(test (robdd (robdd-test-vars1) (, Nil (Cons ⊤ (Cons ⊥ Nil))))
       (¬ x1))
!(test (robdd (robdd-test-vars1) (, Nil (Cons ⊥ (Cons ⊤ Nil))))
       x1)

;; Disjunction x1 ∨ x2.
!(test (robdd (robdd-test-vars2)
              (, Nil (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil))))))
       (∨ x1 x2))

;; Even parity of two variables.
!(test (robdd (robdd-test-vars2)
              (, Nil (Cons ⊤ (Cons ⊥ (Cons ⊥ (Cons ⊤ Nil))))))
       (∨ (∧ x1 x2) (∧ (¬ x1) (¬ x2))))

;; Exhaustive property tests
;; =========================
;;
;; All tables of arity 0..3.  For each table the converted formula must
;; agree with the truth table and contain no ite.

(= (robdd-test-table-failures $vars $outputs)
   (let* (($table (, (robdd-test-range 0 (robdd-test-length $outputs))
                     $outputs))
          ($formula (robdd $vars $table)))
     (#+ (if (== (robdd-test-check $formula $outputs $vars) 0) 0 1)
         (if (robdd-test-no-ite $formula) 0 1))))

(= (robdd-test-all-tables $rows)
   (if (== $rows 0)
       (Cons Nil Nil)
       (robdd-test-append
          (robdd-test-prepend ⊤ (robdd-test-all-tables (#- $rows 1)))
          (robdd-test-prepend ⊥ (robdd-test-all-tables (#- $rows 1))))))

(= (robdd-test-prepend $o Nil) Nil)
(= (robdd-test-prepend $o (Cons $t $ts))
   (Cons (Cons $o $t) (robdd-test-prepend $o $ts)))

(= (robdd-test-append Nil $ys) $ys)
(= (robdd-test-append (Cons $x $xs) $ys)
   (Cons $x (robdd-test-append $xs $ys)))

(= (robdd-test-tables $vars Nil) 0)
(= (robdd-test-tables $vars (Cons $outputs $rest))
   (#+ (robdd-test-table-failures $vars $outputs)
       (robdd-test-tables $vars $rest)))

(= (robdd-test-vars $n) (robdd-test-vars-from 1 $n))
(= (robdd-test-vars-from $i $n)
   (if (> $i $n)
       Nil
       (Cons (atom_concat "x" $i)
             (robdd-test-vars-from (#+ $i 1) $n))))

(= (robdd-check-all $n)
   (robdd-test-tables (robdd-test-vars $n)
                      (robdd-test-all-tables (pow-math 2 $n))))

!(test (robdd-check-all 0) 0)
!(test (robdd-check-all 1) 0)
!(test (robdd-check-all 2) 0)
!(test (robdd-check-all 3) 0)

;; A few larger functions.
(= (robdd-test-parity $i $n)
   (if (== $n 0)
       False
       (if (== (#mod $i 2) 1)
           (not (robdd-test-parity (#div $i 2) (#- $n 1)))
           (robdd-test-parity (#div $i 2) (#- $n 1)))))

(= (robdd-test-popcount $i $n)
   (if (== $n 0)
       0
       (#+ (#mod $i 2)
           (robdd-test-popcount (#div $i 2) (#- $n 1)))))

(= (robdd-test-majority $i $n)
   (> (#* 2 (robdd-test-popcount $i $n)) $n))

(= (robdd-test-parity-outputs $i $n)
   (if (== $i (pow-math 2 $n))
       Nil
       (Cons (if (robdd-test-parity $i $n) ⊤ ⊥)
             (robdd-test-parity-outputs (#+ $i 1) $n))))

(= (robdd-test-majority-outputs $i $n)
   (if (== $i (pow-math 2 $n))
       Nil
       (Cons (if (robdd-test-majority $i $n) ⊤ ⊥)
             (robdd-test-majority-outputs (#+ $i 1) $n))))

(= (robdd-test-disjunction-outputs $i $n)
   (if (== $i (pow-math 2 $n))
       Nil
       (Cons (if (> $i 0) ⊤ ⊥)
             (robdd-test-disjunction-outputs (#+ $i 1) $n))))

!(test (robdd-test-table-failures (robdd-test-vars 4)
                                  (robdd-test-parity-outputs 0 4)) 0)
!(test (robdd-test-table-failures (robdd-test-vars 4)
                                  (robdd-test-majority-outputs 0 4)) 0)
!(test (robdd-test-table-failures (robdd-test-vars 4)
                                  (robdd-test-disjunction-outputs 0 4)) 0)
!(test (robdd-test-table-failures (robdd-test-vars 5)
                                  (robdd-test-parity-outputs 0 5)) 0)
