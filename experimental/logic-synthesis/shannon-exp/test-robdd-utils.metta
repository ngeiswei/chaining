;; Test helpers for the ROBDD experiments
;; ======================================
;;
;; These are test-only utilities: truth-table indexing, evaluation of an
;; ite-free ∧/∨/¬ formula, and row-by-row checks.

;; List helpers.
(= (robdd-test-first (Cons $x $xs)) $x)
(= (robdd-test-rest (Cons $x $xs)) $xs)

(= (robdd-test-nth $i $xs)
   (if (== $i 0)
       (robdd-test-first $xs)
       (robdd-test-nth (#- $i 1) (robdd-test-rest $xs))))

(= (robdd-test-length Nil) 0)
(= (robdd-test-length (Cons $x $xs)) (#+ 1 (robdd-test-length $xs)))

(= (robdd-test-range $i $n)
   (if (== $i $n)
       Nil
       (Cons $i (robdd-test-range (#+ $i 1) $n))))

(= (robdd-test-bit $i $k)
   (#mod (#div $i (pow-math 2 $k)) 2))

;; Position of a variable in the ordered variable list.
(= (robdd-test-var-index $v $vars $k)
   (if (== $vars Nil)
       -1
       (if (== $v (robdd-test-first $vars))
           $k
           (robdd-test-var-index $v (robdd-test-rest $vars) (#+ $k 1)))))

(= (robdd-test-literal-holds $v $i $vars)
   (let* (($k (robdd-test-var-index $v $vars 0))
          ($bit (robdd-test-bit $i $k)))
     (== $bit 1)))

;; Extractors for the three connectives of the final formula.
(= (robdd-test-not-arg (¬ $f)) $f)
(= (robdd-test-and-fst (∧ $a $b)) $a)
(= (robdd-test-and-snd (∧ $a $b)) $b)
(= (robdd-test-or-fst (∨ $a $b)) $a)
(= (robdd-test-or-snd (∨ $a $b)) $b)

;; Evaluate an ite-free formula: constants, literals, ¬, ∧, ∨.
(= (robdd-test-holds $f $i $vars)
   (if (== $f 𝔽)
       False
       (if (== $f 𝕋)
           True
           (if (is-expr $f)
               (case (car-atom $f)
                 ((¬ (not (robdd-test-holds (robdd-test-not-arg $f) $i $vars)))
                  (∧ (and (robdd-test-holds (robdd-test-and-fst $f) $i $vars)
                          (robdd-test-holds (robdd-test-and-snd $f) $i $vars)))
                  (∨ (or (robdd-test-holds (robdd-test-or-fst $f) $i $vars)
                         (robdd-test-holds (robdd-test-or-snd $f) $i $vars)))
                  ($else False)))
               (robdd-test-literal-holds $f $i $vars)))))

;; Number of rows on which the formula disagrees with the truth table.
(= (robdd-test-row-failures $formula $outputs $vars $i)
   (if (== $outputs Nil)
       0
       (#+ (if (== (robdd-test-holds $formula $i $vars)
                   (== (robdd-test-first $outputs) ⊤))
               0
               1)
           (robdd-test-row-failures $formula
                                    (robdd-test-rest $outputs)
                                    $vars
                                    (#+ $i 1)))))

;; 0 iff the formula matches the complete truth table.
(= (robdd-test-check $formula $outputs $vars)
   (robdd-test-row-failures $formula $outputs $vars 0))

;; Does a formula contain no ite symbol anywhere?  The generated formulas
;; use only ∧, ∨ and ¬ around variables and constants, so the check can
;; follow those connectives directly.
(= (robdd-test-no-ite $f)
   (if (== $f 𝔽)
       True
       (if (== $f 𝕋)
           True
           (if (is-expr $f)
               (case (car-atom $f)
                 ((ite False)
                  (¬ (robdd-test-no-ite (robdd-test-not-arg $f)))
                  (∧ (and (robdd-test-no-ite (robdd-test-and-fst $f))
                          (robdd-test-no-ite (robdd-test-and-snd $f))))
                  (∨ (and (robdd-test-no-ite (robdd-test-or-fst $f))
                          (robdd-test-no-ite (robdd-test-or-snd $f))))
                  ($else False)))
               True))))
