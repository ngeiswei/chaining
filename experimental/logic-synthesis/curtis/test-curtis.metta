;; Tests for curtis.metta
;; =====================
;;
;; Run from this directory with
;;
;;   sh ~/Work/TrueAGI/PeTTa/run.sh ./test-curtis.metta
;;
;; The tests check:
;;   - literal counting and substitution;
;;   - exact small factorizations (AND, OR, a(b∨c), ab∨cd);
;;   - the formula produced for every 2-variable function;
;;   - selected 3-variable functions.
;;
;; The implementation is exact only within the disjoint Ashenhurst plus
;; two-block bi-decomposition search space, plus the direct DNF/BCF upper
;; bounds.  It is not a global algebraic factored-form minimizer; see
;; README.md.

!(import! &self ./curtis.metta)

;; Formula evaluation against a minterm
;; -------------------------------------
(= (curtis-test-first (Cons $x $xs)) $x)
(= (curtis-test-rest (Cons $x $xs)) $xs)

(= (curtis-test-nth $i $xs)
   (if (== $i 0)
       (curtis-test-first $xs)
       (curtis-test-nth (#- $i 1) (curtis-test-rest $xs))))

(= (curtis-test-length Nil) 0)
(= (curtis-test-length (Cons $x $xs)) (#+ 1 (curtis-test-length $xs)))

(= (curtis-test-range $i $n)
   (if (> $i $n)
       Nil
       (Cons $i (curtis-test-range (#+ $i 1) $n))))

(= (curtis-test-bit $i $k)
   (#mod (#div $i (pow-math 2 $k)) 2))

(= (curtis-test-var-index $v $vars $i)
   (if (== $vars Nil)
       -1
       (if (== $v (curtis-test-first $vars))
           $i
           (curtis-test-var-index $v (curtis-test-rest $vars) (#+ $i 1)))))

(= (curtis-test-literal-holds $v $i $vars)
   (== (curtis-test-bit $i (curtis-test-var-index $v $vars 0)) 1))

(= (curtis-test-and-fst (∧ $a $b)) $a)
(= (curtis-test-and-snd (∧ $a $b)) $b)
(= (curtis-test-or-fst (∨ $a $b)) $a)
(= (curtis-test-or-snd (∨ $a $b)) $b)
(= (curtis-test-not-arg (¬ $a)) $a)

(= (curtis-test-holds $f $i $vars)
   (if (== $f 𝔽)
       False
       (if (== $f 𝕋)
           True
           (if (is-expr $f)
               (case (car-atom $f)
                 ((∧ (and (curtis-test-holds (curtis-test-and-fst $f) $i $vars)
                          (curtis-test-holds (curtis-test-and-snd $f) $i $vars)))
                  (∨ (or (curtis-test-holds (curtis-test-or-fst $f) $i $vars)
                         (curtis-test-holds (curtis-test-or-snd $f) $i $vars)))
                  (¬ (not (curtis-test-holds (curtis-test-not-arg $f) $i $vars)))
                  ($else False)))
               (curtis-test-literal-holds $f $i $vars)))))

(= (curtis-test-row-failures $formula $outputs $vars $i)
   (if (== $outputs Nil)
       0
       (#+ (if (== (curtis-test-holds $formula $i $vars)
                   (== (curtis-test-first $outputs) ⊤))
               0
               1)
           (curtis-test-row-failures $formula
                                     (curtis-test-rest $outputs)
                                     $vars
                                     (#+ $i 1)))))

(= (curtis-test-table-check $formula $outputs $vars)
   (curtis-test-row-failures $formula $outputs $vars 0))

;; Unit tests: cost and substitution
;; --------------------------------
!(test (curtis-literal-count 𝔽) 0)
!(test (curtis-literal-count 𝕋) 0)
!(test (curtis-literal-count a) 1)
!(test (curtis-literal-count (¬ a)) 1)
!(test (curtis-literal-count (∧ a (¬ b))) 2)
!(test (curtis-literal-count (∨ (∧ a b) (∧ c d))) 4)

!(test (curtis-subst (∧ g1 c)
                     (Cons (, g1 (∧ a b)) Nil))
       (∧ (∧ a b) c))
!(test (curtis-subst (∨ g1 (¬ g2))
                     (Cons (, g1 (∧ a b))
                           (Cons (, g2 (∨ c d)) Nil)))
       (∨ (∧ a b) (¬ (∨ c d))))

;; Exact examples
;; --------------
(= (vars2) (Cons a (Cons b Nil)))
(= (outs-and) (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤ Nil)))))
(= (outs-or) (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil)))))

!(test (curtis-minimal (vars2) (, Nil (outs-and))) (, 2 (∧ a b)))
!(test (curtis-minimal (vars2) (, Nil (outs-or))) (, 2 (∨ a b)))

(= (vars3) (Cons a (Cons b (Cons c Nil))))
;; f = a ∧ (b ∨ c)
(= (outs-abc) (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊥ (Cons ⊤ Nil)))))))))

!(test (curtis-pair-fst (curtis-minimal (vars3) (, Nil (outs-abc)))) 3)
!(test (curtis-test-table-check
         (curtis (vars3) (, Nil (outs-abc)))
         (outs-abc)
         (vars3))
       0)

;; f = ab ∨ cd
(= (vars4) (Cons a (Cons b (Cons c (Cons d Nil)))))
(= (outs-abcd) (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤ (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤ (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil)))))))))))))))))

!(test (curtis-pair-fst (curtis-minimal (vars4) (, Nil (outs-abcd)))) 4)
!(test (curtis-test-table-check
         (curtis (vars4) (, Nil (outs-abcd)))
         (outs-abcd)
         (vars4))
       0)


;; Majority of three: the bi-decomposition finds the 5-literal form.
(= (outs-maj3) (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil)))))))))

;; Every two-variable function
;; ---------------------------
(= (curtis-test-all-tables $rows)
   (if (== $rows 0)
       (Cons Nil Nil)
       (curtis-test-append
          (curtis-test-prepend ⊤ (curtis-test-all-tables (#- $rows 1)))
          (curtis-test-prepend ⊥ (curtis-test-all-tables (#- $rows 1))))))

(= (curtis-test-prepend $o Nil) Nil)
(= (curtis-test-prepend $o (Cons $t $ts))
   (Cons (Cons $o $t) (curtis-test-prepend $o $ts)))

(= (curtis-test-append Nil $ys) $ys)
(= (curtis-test-append (Cons $x $xs) $ys)
   (Cons $x (curtis-test-append $xs $ys)))

(= (curtis-test-vars $n) (curtis-test-vars-from 1 $n))
(= (curtis-test-vars-from $i $n)
   (if (> $i $n)
       Nil
       (Cons (atom_concat "x" $i)
             (curtis-test-vars-from (#+ $i 1) $n))))

(= (curtis-test-table-failures $vars $outputs)
   (curtis-test-table-check
      (curtis $vars (, Nil $outputs))
      $outputs
      $vars))

(= (curtis-test-tables $vars Nil) 0)
(= (curtis-test-tables $vars (Cons $outputs $rest))
   (#+ (curtis-test-table-failures $vars $outputs)
       (curtis-test-tables $vars $rest)))

(= (curtis-test-vars2) (Cons x1 (Cons x2 Nil)))
!(test (curtis-test-tables (curtis-test-vars2)
                           (curtis-test-all-tables 4))
       0)

;; Selected three-variable functions
;; ---------------------------------
!(test (curtis-test-table-failures (curtis-test-vars 3)
                                  (curtis-test-all-tables 8))
       0)
