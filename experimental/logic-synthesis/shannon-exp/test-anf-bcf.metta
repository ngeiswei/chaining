;; Tests for the generic Shannon recursion and its ANF/BCF specializations
;; ======================================================================
;;
;; Run from this directory with
;;
;;   sh ~/Work/TrueAGI/PeTTa/run.sh ./test-anf-bcf.metta
;;
;; The suite checks:
;;
;;   1. the generic recursion's table splitting and base cases, using a
;;      toy combine that records the recursion tree;
;;   2. the ANF combine and prefix helpers directly;
;;   3. every Boolean function of arity 0..3 twice:
;;        - ANF against an independent subset/Möbius oracle;
;;        - BCF against the direct bcf.metta implementation;
;;   4. a few larger functions (parity, majority, disjunction, mux).
;;
;; The ANF oracle below computes each ANF coefficient by the defining
;; Möbius sum over subsets:
;;
;;   a_S = ⊕_{T ⊆ S} f(T)
;;
;; It then builds the canonical formula from those coefficients.  This is
;; independent of the Shannon recursion, so it checks more than "the two
;; implementations agree on their recursion".

!(import! &self ./shannon.metta)
!(import! &self ./anf.metta)
!(import! &self ./bcf.metta)

;; Basic list helpers for the truth tables and the oracle.
(= (anf-bcf-test-first (Cons $x $xs)) $x)
(= (anf-bcf-test-rest (Cons $x $xs)) $xs)

(= (anf-bcf-test-nth $i $xs)
   (if (== $i 0)
       (anf-bcf-test-first $xs)
       (anf-bcf-test-nth (#- $i 1) (anf-bcf-test-rest $xs))))

(= (anf-bcf-test-length Nil) 0)
(= (anf-bcf-test-length (Cons $x $xs)) (#+ 1 (anf-bcf-test-length $xs)))

(= (anf-bcf-test-range $i $n)
   (if (== $i $n)
       Nil
       (Cons $i (anf-bcf-test-range (#+ $i 1) $n))))

(= (anf-bcf-test-bit $i $k)
   (#mod (#div $i (pow-math 2 $k)) 2))

;; Boolean XOR, for the Möbius coefficient sums.
(= (anf-bcf-test-xor $a $b)
   (if (== $a $b) False True))

;; Is T a subset of S, reading the bits below n?
(= (anf-bcf-test-subset? $t $s $n $k)
   (if (== $k $n)
       True
       (if (== (anf-bcf-test-bit $t $k) 1)
           (if (== (anf-bcf-test-bit $s $k) 1)
               (anf-bcf-test-subset? $t $s $n (#+ $k 1))
               False)
           (anf-bcf-test-subset? $t $s $n (#+ $k 1)))))

;; The Möbius sum for the coefficient of the cube selected by mask S.
(= (anf-bcf-test-coeff $outs $s $n $t $acc)
   (if (== $t (pow-math 2 $n))
       $acc
       (anf-bcf-test-coeff
          $outs $s $n (#+ $t 1)
          (if (anf-bcf-test-subset? $t $s $n 0)
              (anf-bcf-test-xor $acc
                                (== (anf-bcf-test-nth $t $outs) ⊤))
              $acc))))

;; The cube selected by mask S over the variables, first variable = bit 0.
(= (anf-bcf-test-cube $vars $s)
   (if (== $vars Nil)
       𝕋
       (let* (($v (anf-bcf-test-first $vars))
              ($vs (anf-bcf-test-rest $vars))
              ($c (anf-bcf-test-cube $vs (#div $s 2))))
         (if (== (#mod $s 2) 1)
             (anf-conjoin $v $c)
             $c))))

;; Build the ANF formula from the coefficients, inserting cubes in @< order.
(= (anf-bcf-test-oracle $vars $outs $n $s $acc)
   (if (== $s (pow-math 2 $n))
       $acc
       (anf-bcf-test-oracle
          $vars $outs $n (#+ $s 1)
          (if (anf-bcf-test-coeff $outs $s $n 0 False)
              (anf-concat $acc (anf-bcf-test-cube $vars $s))
              $acc))))

(= (anf-bcf-test-oracle-formula $vars $outs)
   (anf-bcf-test-oracle $vars $outs
                        (anf-bcf-test-length $vars)
                        0 𝔽))

;; The truth table pair (,(indices) (outputs)) for a list of outputs.
(= (anf-bcf-test-table-pair $outputs)
   (, (anf-bcf-test-range 0 (anf-bcf-test-length $outputs))
      $outputs))

;; One table contributes 0 failures only if both specializations match
;; their independent references.
(= (anf-bcf-test-table $vars $outputs)
   (let* (($table (anf-bcf-test-table-pair $outputs))
          ($anf (anf-shannon $vars $table))
          ($anf-ref (anf-bcf-test-oracle-formula $vars $outputs))
          ($bcf (bcf-shannon $vars $table))
          ($bcf-ref (bcf $vars $table)))
     (#+ (if (== $anf $anf-ref) 0 1)
         (if (== $bcf $bcf-ref) 0 1))))

;; All output lists of length rows, in lexicographic order.
(= (anf-bcf-test-all-tables $rows)
   (if (== $rows 0)
       (Cons Nil Nil)
       (anf-bcf-test-append
          (anf-bcf-test-prepend ⊤ (anf-bcf-test-all-tables (#- $rows 1)))
          (anf-bcf-test-prepend ⊥ (anf-bcf-test-all-tables (#- $rows 1))))))

(= (anf-bcf-test-prepend $o Nil) Nil)
(= (anf-bcf-test-prepend $o (Cons $t $ts))
   (Cons (Cons $o $t) (anf-bcf-test-prepend $o $ts)))

(= (anf-bcf-test-append Nil $ys) $ys)
(= (anf-bcf-test-append (Cons $x $xs) $ys)
   (Cons $x (anf-bcf-test-append $xs $ys)))

(= (anf-bcf-test-tables $vars Nil) 0)
(= (anf-bcf-test-tables $vars (Cons $outputs $rest))
   (#+ (anf-bcf-test-table $vars $outputs)
       (anf-bcf-test-tables $vars $rest)))

;; Variables x1, ..., xn.  They are ordered by @< for n <= 9.
(= (anf-bcf-test-vars $n) (anf-bcf-test-vars-from 1 $n))
(= (anf-bcf-test-vars-from $i $n)
   (if (> $i $n)
       Nil
       (Cons (atom_concat "x" $i)
             (anf-bcf-test-vars-from (#+ $i 1) $n))))

(= (anf-bcf-check-all $n)
   (anf-bcf-test-tables (anf-bcf-test-vars $n)
                        (anf-bcf-test-all-tables (pow-math 2 $n))))

;; The generic recursion
;; ====================
;;
;; A toy combine records the recursion tree, so the generic control
;; structure can be checked without involving either normal form.

(= (anf-bcf-test-shape-combine $v $f₀ $f₁)
   (node $v $f₀ $f₁))

!(test (shannon-evens Nil) Nil)
!(test (shannon-evens (Cons a (Cons b (Cons c (Cons d Nil)))))
       (Cons a (Cons c Nil)))
!(test (shannon-odds Nil) Nil)
!(test (shannon-odds (Cons a (Cons b (Cons c (Cons d Nil)))))
       (Cons b (Cons d Nil)))

;; Base cases: one output, no variable left.
!(test (shannon Nil (Cons ⊤ Nil) anf-bcf-test-shape-combine 𝕋 𝔽) 𝕋)
!(test (shannon Nil (Cons ⊥ Nil) anf-bcf-test-shape-combine 𝕋 𝔽) 𝔽)
!(test (shannon Nil (Cons ⊤ Nil) anf-bcf-test-shape-combine ONE ZERO) ONE)
!(test (shannon Nil (Cons ⊥ Nil) anf-bcf-test-shape-combine ONE ZERO) ZERO)

;; Table [⊤, ⊥, ⊥, ⊤] over x1, x2:
;;   f0 = [⊤, ⊥] over x2, f1 = [⊥, ⊤] over x2.
!(test (shannon (Cons x1 (Cons x2 Nil))
                (Cons ⊤ (Cons ⊥ (Cons ⊥ (Cons ⊤ Nil))))
                anf-bcf-test-shape-combine 𝕋 𝔽)
       (node x1 (node x2 𝕋 𝔽) (node x2 𝔽 𝕋)))

;; ANF helpers
;; ===========
!(test (anf-xor? (⊻ x1 x2)) True)
!(test (anf-xor? (∧ x1 x2)) False)
!(test (anf-conjoin x1 𝕋) x1)
!(test (anf-conjoin x1 x2) (∧ x1 x2))

!(test (anf-concat 𝔽 x1) x1)
!(test (anf-concat x1 𝔽) x1)
!(test (anf-concat x1 x1) 𝔽)
!(test (anf-concat x1 x2) (⊻ x1 x2))
!(test (anf-concat (⊻ x1 x2) (⊻ x2 x3)) (⊻ x1 x3))

;; Prefixing must preserve @< order, including when 𝕋 is present.
!(test (anf-prefix x1 (⊻ x2 x3))
       (⊻ (∧ x1 x2) (∧ x1 x3)))
!(test (anf-prefix x1 (⊻ x2 𝕋))
       (⊻ x1 (∧ x1 x2)))

;; A0 = 1, A1 = 0 gives ¬x = 1 ⊻ x.
!(test (anf-combine x1 𝕋 𝔽) (⊻ x1 𝕋))
;; A0 = 0, A1 = 1 gives x.
!(test (anf-combine x1 𝔽 𝕋) x1)
;; Constants.
!(test (anf-combine x1 𝕋 𝕋) 𝕋)
!(test (anf-combine x1 𝔽 𝔽) 𝔽)
;; A0 = x2, A1 = x3:
;;   x2 ⊻ x1·(x2 ⊻ x3) = x1·x2 ⊻ x1·x3 ⊻ x2.
!(test (anf-combine x1 x2 x3)
       (⊻ x2 (⊻ (∧ x1 x2) (∧ x1 x3))))

;; ANF specializations on exact tables.
(= (anf-bcf-test-vars1) (Cons x1 Nil))
(= (anf-bcf-test-vars2) (Cons x1 (Cons x2 Nil)))

!(test (anf-shannon (anf-bcf-test-vars1)
                    (, Nil (Cons ⊤ (Cons ⊥ Nil))))
       (⊻ x1 𝕋))
!(test (anf-shannon (anf-bcf-test-vars1)
                    (, Nil (Cons ⊥ (Cons ⊤ Nil))))
       x1)
;; Disjunction of two variables: x1 ⊻ x2 ⊻ x1·x2.
!(test (anf-shannon (anf-bcf-test-vars2)
                    (, Nil (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil))))))
       (⊻ x1 (⊻ x2 (∧ x1 x2))))
;; Even parity of two variables: 1 ⊻ x1 ⊻ x2.
!(test (anf-shannon (anf-bcf-test-vars2)
                    (, Nil (Cons ⊤ (Cons ⊥ (Cons ⊥ (Cons ⊤ Nil))))))
       (⊻ x1 (⊻ x2 𝕋)))

;; BCF specialization agrees with the direct BCF on the same tables.
!(test (bcf-shannon (anf-bcf-test-vars2)
                    (, Nil (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil))))))
       (bcf (anf-bcf-test-vars2)
            (, Nil (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil)))))))
!(test (bcf-shannon (anf-bcf-test-vars2)
                    (, Nil (Cons ⊤ (Cons ⊥ (Cons ⊥ (Cons ⊤ Nil))))))
       (bcf (anf-bcf-test-vars2)
            (, Nil (Cons ⊤ (Cons ⊥ (Cons ⊥ (Cons ⊤ Nil)))))))

;; Exhaustive property tests
;; =========================
;;
;; Every Boolean function of arity 0, 1, 2 and 3.  Arity 3 is all 256
;; functions; arity 4 would be all 65536, too many for a unit test.
!(test (anf-bcf-check-all 0) 0)
!(test (anf-bcf-check-all 1) 0)
!(test (anf-bcf-check-all 2) 0)
!(test (anf-bcf-check-all 3) 0)

;; A few larger functions.
(= (anf-bcf-test-parity $i $n)
   (if (== $n 0)
       False
       (if (== (#mod $i 2) 1)
           (not (anf-bcf-test-parity (#div $i 2) (#- $n 1)))
           (anf-bcf-test-parity (#div $i 2) (#- $n 1)))))

(= (anf-bcf-test-popcount $i $n)
   (if (== $n 0)
       0
       (#+ (#mod $i 2)
           (anf-bcf-test-popcount (#div $i 2) (#- $n 1)))))

(= (anf-bcf-test-majority $i $n)
   (> (#* 2 (anf-bcf-test-popcount $i $n)) $n))

(= (anf-bcf-test-parity-outputs $i $n)
   (if (== $i (pow-math 2 $n))
       Nil
       (Cons (if (anf-bcf-test-parity $i $n) ⊤ ⊥)
             (anf-bcf-test-parity-outputs (#+ $i 1) $n))))

(= (anf-bcf-test-majority-outputs $i $n)
   (if (== $i (pow-math 2 $n))
       Nil
       (Cons (if (anf-bcf-test-majority $i $n) ⊤ ⊥)
             (anf-bcf-test-majority-outputs (#+ $i 1) $n))))

(= (anf-bcf-test-disjunction-outputs $i $n)
   (if (== $i (pow-math 2 $n))
       Nil
       (Cons (if (> $i 0) ⊤ ⊥)
             (anf-bcf-test-disjunction-outputs (#+ $i 1) $n))))

!(test (anf-bcf-test-table (anf-bcf-test-vars 4)
                           (anf-bcf-test-parity-outputs 0 4)) 0)
!(test (anf-bcf-test-table (anf-bcf-test-vars 4)
                           (anf-bcf-test-majority-outputs 0 4)) 0)
!(test (anf-bcf-test-table (anf-bcf-test-vars 4)
                           (anf-bcf-test-disjunction-outputs 0 4)) 0)
;; Parity of five variables exercises a larger BCF (16 primes) and a
;; larger ANF oracle (2^5 coefficients).
!(test (anf-bcf-test-table (anf-bcf-test-vars 5)
                           (anf-bcf-test-parity-outputs 0 5)) 0)
