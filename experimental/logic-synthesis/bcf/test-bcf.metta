;; Tests for bcf.metta
;; ===================
;;
;; Run from this directory with
;;
;;   sh ~/Work/TrueAGI/PeTTa/run.sh ./test-bcf.metta
;;
;; bcf-primes is recursive over the truth table and keeps every
;; intermediate sum of products as a formula; bcf is the public entry
;; point returning the same formula.  The unit tests below check the cube
;; and formula operations one by one, then a few exact formulas.  The
;; property tests check, for a whole family of truth tables, that the
;; formula computed by bcf
;;
;;   1. has the value prescribed by the truth table on every minterm;
;;   2. is a sum of products no term of which absorbs another one;
;;   3. is syllogistic: the consensus of any two terms, when it exists,
;;      is covered by a term of the formula.
;;
;; A sum of products with these three properties is the Blake canonical
;; form: it equals the function (point 1), it is already absorbed
;; (point 2), and by Brown's Theorem A.3.1 (Boolean Reasoning) a sum of
;; products for a function is syllogistic exactly when it contains every
;; prime implicant of the function (point 3).  Checking pairwise
;; consensuses, rather than all implicants, is enough by Brown's Theorem
;; A.2.3: an SOP formula that is not syllogistic has two terms with
;; exactly one opposition whose consensus is not formally included.
;; This checks the algorithm without enumerating all prime implicants,
;; so it also applies to functions with many variables.
;;
;; The property tests still use lists to build and read the truth
;; tables, which is unavoidable: the input itself is a list.  The
;; department under test (bcf and the formula operations) never builds
;; lists of cubes.

!(import! &self ./bcf.metta)

;; Literals
;; --------
!(test (bcf-var (¬ x₁)) x₁)
!(test (bcf-var x₁) x₁)
!(test (bcf-complement (¬ x₁)) x₁)
!(test (bcf-complement x₁) (¬ x₁))
!(test (bcf-positive? (¬ x₁)) False)
!(test (bcf-positive? x₁) True)
!(test (bcf-negative? (¬ x₁)) True)
!(test (bcf-negative? x₁) False)

;; Expressions and constructors
;; ----------------------------
!(test (bcf-conjunction? (∧ x₁ x₂)) True)
!(test (bcf-conjunction? x₁) False)
!(test (bcf-conjunction? (¬ x₁)) False)
!(test (bcf-disjunction? (∨ x₁ x₂)) True)
!(test (bcf-disjunction? (∧ x₁ x₂)) False)
!(test (bcf-disjunction? x₁) False)

!(test (bcf-conjoin x₁ 𝕋) x₁)
!(test (bcf-conjoin (¬ x₁) 𝕋) (¬ x₁))
!(test (bcf-conjoin x₁ x₂) (∧ x₁ x₂))
!(test (bcf-conjoin x₁ (∧ x₂ x₃)) (∧ x₁ (∧ x₂ x₃)))

!(test (bcf-conj-fst (∧ x₁ x₂)) x₁)
!(test (bcf-conj-snd (∧ x₁ x₂)) x₂)
!(test (bcf-first-term (∨ x₁ x₂)) x₁)
!(test (bcf-rest-terms (∨ x₁ x₂)) x₂)
!(test (bcf-rest-terms (∨ x₁ (∨ x₂ x₃))) (∨ x₂ x₃))

;; Cube membership and covering
;; ----------------------------
!(test (bcf-member x₁ (∧ x₁ x₂)) True)
!(test (bcf-member x₂ (∧ x₁ x₂)) True)
!(test (bcf-member (¬ x₁) (∧ x₁ x₂)) False)
!(test (bcf-member x₁ 𝕋) False)

;; 𝕋, the empty conjunction, covers every cube.
!(test (bcf-covers 𝕋 (∧ x₁ x₂)) True)
!(test (bcf-covers 𝕋 𝕋) True)
!(test (bcf-covers x₁ (∧ x₁ x₂)) True)
!(test (bcf-covers (∧ x₁ x₂) x₁) False)
!(test (bcf-covers (∧ x₁ x₂) (∧ x₁ (∧ x₂ x₃))) True)
!(test (bcf-covers (∧ x₂ x₃) (∧ x₁ x₃)) False)

;; Inserting literals into a cube
;; ------------------------------
!(test (bcf-insert-literal x₁ 𝕋) x₁)
!(test (bcf-insert-literal x₀ (∧ x₁ x₂)) (∧ x₀ (∧ x₁ x₂)))
!(test (bcf-insert-literal x₂ (∧ x₁ x₃)) (∧ x₁ (∧ x₂ x₃)))
!(test (bcf-insert-literal x₃ (∧ x₁ x₂)) (∧ x₁ (∧ x₂ x₃)))
!(test (bcf-insert-literal x₁ (∧ x₁ x₂)) (∧ x₁ x₂))
!(test (bcf-insert-literal (¬ x₁) (∧ x₁ x₂)) 𝔽)

;; Products of cubes
;; -----------------
;; 𝕋 is the unit of the product; repeated literals are emitted once;
;; conflicting products are 0 = 𝔽; the result stays ordered.
!(test (bcf-cube-product 𝕋 (∧ x₁ x₂)) (∧ x₁ x₂))
!(test (bcf-cube-product (∧ x₁ x₂) 𝕋) (∧ x₁ x₂))
!(test (bcf-cube-product x₁ x₂) (∧ x₁ x₂))
!(test (bcf-cube-product x₂ x₁) (∧ x₁ x₂))
!(test (bcf-cube-product (∧ x₁ x₂) (∧ x₁ x₃)) (∧ x₁ (∧ x₂ x₃)))
!(test (bcf-cube-product (∧ x₁ x₂) (∧ x₂ x₃)) (∧ x₁ (∧ x₂ x₃)))
!(test (bcf-cube-product x₁ (¬ x₁)) 𝔽)
!(test (bcf-cube-product (∧ x₁ x₂) (∧ (¬ x₂) x₃)) 𝔽)

;; Formulas: disjunction, merging, coverage
;; ----------------------------------------
!(test (bcf-disjoin-cube x₁ 𝔽) x₁)
!(test (bcf-disjoin-cube x₁ x₂) (∨ x₁ x₂))
!(test (bcf-disjoin-cube x₁ (∨ x₂ x₃)) (∨ x₁ (∨ x₂ x₃)))

!(test (bcf-merge-formulas 𝔽 (∨ x₁ x₂)) (∨ x₁ x₂))
!(test (bcf-merge-formulas (∨ x₁ x₂) 𝔽) (∨ x₁ x₂))
!(test (bcf-merge-formulas x₁ x₂) (∨ x₁ x₂))
!(test (bcf-merge-formulas (∨ x₁ x₂) (∨ x₃ x₄))
       (∨ x₁ (∨ x₂ (∨ x₃ x₄))))

!(test (bcf-covered-by-formula 𝔽 x₁) False)
!(test (bcf-covered-by-formula 𝕋 x₁) True)
!(test (bcf-covered-by-formula x₁ x₁) True)
!(test (bcf-covered-by-formula x₁ (∧ x₁ x₂)) True)
!(test (bcf-covered-by-formula (∧ x₁ x₂) x₁) False)
!(test (bcf-covered-by-formula (∨ x₂ (∧ x₁ x₂)) x₁) False)
!(test (bcf-covered-by-formula (∨ x₂ (∧ x₁ x₂)) (∧ x₁ (∧ x₂ x₃))) True)

!(test (bcf-drop-covered-by-formula x₁ 𝔽) 𝔽)
!(test (bcf-drop-covered-by-formula x₁ x₂) x₂)
!(test (bcf-drop-covered-by-formula x₁ (∧ x₁ x₂)) 𝔽)
!(test (bcf-drop-covered-by-formula x₁ (∨ x₂ (∧ x₁ x₂))) x₂)

;; Absorption
;; ----------
!(test (bcf-absorb 𝔽) 𝔽)
!(test (bcf-absorb x₁) x₁)
!(test (bcf-absorb (∨ x₁ (∧ x₁ x₂))) x₁)
!(test (bcf-absorb (∨ (∧ x₁ x₂) x₁)) x₁)
!(test (bcf-absorb (∨ x₁ x₁)) x₁)
!(test (bcf-absorb (∨ (∧ x₁ x₂) (∧ (¬ x₁) x₂)))
       (∨ (∧ x₁ x₂) (∧ (¬ x₁) x₂)))

;; Absorption returns its terms already sorted by @<, whatever the order
;; of its input.
!(test (bcf-absorb (∨ x₂ x₁)) (∨ x₁ x₂))
!(test (bcf-absorb (∨ (∧ (¬ x₁) x₂) (∧ x₁ x₂)))
       (∨ (∧ x₁ x₂) (∧ (¬ x₁) x₂)))
!(test (bcf-absorb (∨ (∧ (¬ x₁) x₂) (∧ x₁ (¬ x₂))))
       (∨ (∧ x₁ (¬ x₂)) (∧ (¬ x₁) x₂)))
!(test (bcf-absorb (∨ x₃ (∨ x₁ (∨ x₂ x₁))))
       (∨ x₁ (∨ x₂ x₃)))

;; Prefixing and relative absorption
;; ---------------------------------
!(test (bcf-prefix-formula x₀ (∨ 𝕋 x₁)) (∨ x₀ (∧ x₀ x₁)))
!(test (bcf-prefix-formula x₀ x₁) (∧ x₀ x₁))
!(test (bcf-prefix-formula (¬ x₀) 𝕋) (¬ x₀))

!(test (bcf-absrel-formula (∨ (∧ x₁ x₂) (∧ (¬ x₁) x₂)) x₁)
       (∧ (¬ x₁) x₂))
!(test (bcf-absrel-formula (∨ (∧ x₁ x₂) (∧ (¬ x₁) x₂)) (¬ x₁))
       (∧ x₁ x₂))
!(test (bcf-absrel-formula (∨ (∧ x₁ x₂) (∧ (¬ x₁) x₂)) 𝔽)
       (∨ (∧ x₁ x₂) (∧ (¬ x₁) x₂)))

;; Term-by-term products of formulas
;; ---------------------------------
!(test (bcf-products-formula 𝔽 (∨ x₁ x₂)) 𝔽)
!(test (bcf-products-formula (∨ x₁ x₂) 𝔽) 𝔽)
!(test (bcf-products-formula 𝕋 (∨ x₁ x₂)) (∨ x₁ x₂))
!(test (bcf-products-formula (∨ x₁ x₂) 𝕋) (∨ x₁ x₂))
!(test (bcf-products-formula (∨ x₁ x₂) (∨ (¬ x₁) x₃))
       (∨ (∧ x₁ x₃) (∨ (∧ (¬ x₁) x₂) (∧ x₂ x₃))))

;; Exact Blake canonical forms
;; ===========================

;; Arity 0
;; -------
!(test (bcf Nil (, (Cons 0 Nil) (Cons ⊤ Nil))) 𝕋)
!(test (bcf Nil (, (Cons 0 Nil) (Cons ⊥ Nil))) 𝔽)

;; Arity 1
;; -------
;; The truth table is read in minterm order: (⊤ ⊥) is true at 0 and
;; false at 1, that is ¬x₁; (⊥ ⊤) is x₁.
!(test (bcf (Cons x₁ Nil) (, Nil (Cons ⊤ (Cons ⊥ Nil)))) (¬ x₁))
!(test (bcf (Cons x₁ Nil) (, Nil (Cons ⊥ (Cons ⊤ Nil)))) x₁)
!(test (bcf (Cons x₁ Nil) (, Nil (Cons ⊤ (Cons ⊤ Nil)))) 𝕋)
!(test (bcf (Cons x₁ Nil) (, Nil (Cons ⊥ (Cons ⊥ Nil)))) 𝔽)

;; Arity 2
;; -------
(= (bcf-test-vars2) (Cons x₁ (Cons x₂ Nil)))

!(test (bcf (bcf-test-vars2) (, Nil (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil))))))
       (∨ x₁ x₂))
!(test (bcf (bcf-test-vars2) (, Nil (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤ Nil))))))
       (∧ x₁ x₂))
!(test (bcf (bcf-test-vars2) (, Nil (Cons ⊥ (Cons ⊤ (Cons ⊥ (Cons ⊤ Nil))))))
       x₁)
!(test (bcf (bcf-test-vars2) (, Nil (Cons ⊥ (Cons ⊥ (Cons ⊤ (Cons ⊤ Nil))))))
       x₂)
!(test (bcf (bcf-test-vars2) (, Nil (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ Nil))))))
       (∨ (∧ x₁ (¬ x₂)) (∧ (¬ x₁) x₂)))
!(test (bcf (bcf-test-vars2) (, Nil (Cons ⊤ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil))))))
       𝕋)
!(test (bcf (bcf-test-vars2) (, Nil (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊥ Nil))))))
       𝔽)

;; Arity 3
;; -------
(= (bcf-test-vars3) (Cons x₁ (Cons x₂ (Cons x₃ Nil))))

;; Majority of three variables.
!(test (bcf (bcf-test-vars3)
            (, Nil (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤
                    (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil))))))))))
       (∨ (∧ x₁ x₂) (∨ (∧ x₁ x₃) (∧ x₂ x₃))))

;; The truth table used in anf-mobius.metta, whose ANF is
;; (⊻ x₁ (⊻ x₃ (⊻ 𝕋 (⊻ (∧ x₁ x₂) (⊻ (∧ x₁ (∧ x₂ x₃)) (∧ x₂ x₃)))))).
;; Its Blake canonical form has the four prime implicants
;; ¬x₁¬x₃, ¬x₁x₂, x₁¬x₂x₃ and x₂¬x₃.
!(test (bcf (bcf-test-vars3)
            (, Nil (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤
                    (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ Nil))))))))))
       (∨ (∧ x₁ (∧ (¬ x₂) x₃))
          (∨ (∧ x₂ (¬ x₃))
             (∨ (∧ (¬ x₁) x₂)
                (∧ (¬ x₁) (¬ x₃))))))

;; bcf-primes itself returns the disjunction of prime implicants, and
;; bcf is the same function under the name of the normal form.
!(test (bcf-primes (bcf-test-vars3)
                   (, Nil (Cons ⊥ (Cons ⊥ (Cons ⊥ (Cons ⊤
                           (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊤ Nil))))))))))
       (∨ (∧ x₁ x₂) (∨ (∧ x₁ x₃) (∧ x₂ x₃))))
!(test (bcf (bcf-test-vars2) (, Nil (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ Nil))))))
       (bcf-primes (bcf-test-vars2) (, Nil (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ Nil)))))))

;; Property tests
;; ==============
;;
;; The helpers below evaluate a formula on a minterm and check the BCF
;; characterization of the header comment.  They traverse formulas, not
;; lists; lists are used only for the truth tables themselves.

;; Generic list accessors for the truth tables.
(= (bcf-test-first (Cons $x $xs)) $x)
(= (bcf-test-rest (Cons $x $xs)) $xs)

(= (bcf-test-nth $i $xs)
   (if (== $i 0)
       (bcf-test-first $xs)
       (bcf-test-nth (#- $i 1) (bcf-test-rest $xs))))

(= (bcf-test-length Nil) 0)
(= (bcf-test-length (Cons $x $xs)) (#+ 1 (bcf-test-length $xs)))

(= (bcf-test-range $i $n)
   (if (== $i $n)
       Nil
       (Cons $i (bcf-test-range (#+ $i 1) $n))))

;; Bit $k of the minterm index $i.
(= (bcf-test-bit $i $k) (#mod (#div $i (pow-math 2 $k)) 2))

;; Position of the variable $v in the variable list $vars.
(= (bcf-test-var-index $v $vars $k)
   (if (== $vars Nil)
       -1
       (if (== $v (bcf-test-first $vars))
           $k
           (bcf-test-var-index $v (bcf-test-rest $vars) (#+ $k 1)))))

;; Does the literal hold at minterm $i?
(= (bcf-test-literal-holds $l $i $vars)
   (let* (($k (bcf-test-var-index (bcf-var $l) $vars 0))
          ($bit (bcf-test-bit $i $k)))
     (if (bcf-positive? $l)
         (== $bit 1)
         (== $bit 0))))

;; Does the cube hold at minterm $i?
(= (bcf-test-cube-holds $c $i $vars)
   (if (== $c 𝕋)
       True
       (if (bcf-conjunction? $c)
           (and (bcf-test-literal-holds (bcf-conj-fst $c) $i $vars)
                (bcf-test-cube-holds (bcf-conj-snd $c) $i $vars))
           (bcf-test-literal-holds $c $i $vars))))

;; Does the formula hold at minterm $i?
(= (bcf-test-formula-holds $f $i $vars)
   (if (== $f 𝔽)
       False
       (if (bcf-disjunction? $f)
           (or (bcf-test-cube-holds (bcf-first-term $f) $i $vars)
               (bcf-test-formula-holds (bcf-rest-terms $f) $i $vars))
           (bcf-test-cube-holds $f $i $vars))))

;; Number of rows of $outputs on which the formula disagrees with the
;; truth table.
(= (bcf-test-row-failures $formula $outputs $vars $i)
   (if (== $outputs Nil)
       0
       (#+ (if (== (bcf-test-formula-holds $formula $i $vars)
                   (== (bcf-test-first $outputs) ⊤))
               0
               1)
           (bcf-test-row-failures $formula
                                  (bcf-test-rest $outputs)
                                  $vars
                                  (#+ $i 1)))))

;; Number of oppositions between two cubes: the number of variables on
;; which one cube has a literal and the other its complement.
(= (bcf-test-oppositions $c $d)
   (if (== $c 𝕋)
       0
       (if (bcf-conjunction? $c)
           (#+ (if (bcf-member (bcf-complement (bcf-conj-fst $c)) $d) 1 0)
               (bcf-test-oppositions (bcf-conj-snd $c) $d))
           (if (bcf-member (bcf-complement $c) $d) 1 0))))

;; Remove from the cube $c the literals whose complement is in $d.
(= (bcf-test-drop-complements $c $d)
   (if (== $c 𝕋)
       𝕋
       (if (bcf-conjunction? $c)
           (let* (($l (bcf-conj-fst $c))
                  ($r (bcf-conj-snd $c))
                  ($dr (bcf-test-drop-complements $r $d)))
             (if (bcf-member (bcf-complement $l) $d)
                 $dr
                 (bcf-conjoin $l $dr)))
           (if (bcf-member (bcf-complement $c) $d)
               𝕋
               $c))))

;; The consensus of two cubes: the product with the opposed literals
;; removed, when exactly one opposition exists; 𝔽 when it does not
;; exist (Brown, Section 3.2).
(= (bcf-test-consensus $c $d)
   (if (== (bcf-test-oppositions $c $d) 1)
       (bcf-cube-product (bcf-test-drop-complements $c $d)
                         (bcf-test-drop-complements $d $c))
       𝔽))

;; Is the consensus of $c and $d covered by a term of the formula $f?
;; When no consensus exists (other than exactly one opposition), there
;; is nothing to check.
(= (bcf-test-consensus-covered $f $c $d)
   (if (== (bcf-test-oppositions $c $d) 1)
       (let* (($k (bcf-test-consensus $c $d)))
         (if (== $k 𝔽)
             False
             (bcf-covered-by-formula $f $k)))
       True))

;; Is the formula syllogistic?  Check every unordered pair of terms,
;; passing each term only against the terms after it, but always against
;; the whole formula as the set of terms that may cover a consensus: a
;; consensus of two later terms may well be covered by an earlier one.
(= (bcf-test-syllogistic? $f) (bcf-test-syllogistic-terms $f $f))

(= (bcf-test-syllogistic-terms $f $all)
   (if (== $f 𝔽)
       True
       (if (bcf-disjunction? $f)
           (and (bcf-test-consensuses-covered (bcf-first-term $f)
                                              (bcf-rest-terms $f)
                                              $all)
                (bcf-test-syllogistic-terms (bcf-rest-terms $f) $all))
           True)))

(= (bcf-test-consensuses-covered $c $rest $f)
   (if (== $rest 𝔽)
       True
       (if (bcf-disjunction? $rest)
           (and (bcf-test-consensus-covered $f $c (bcf-first-term $rest))
                (bcf-test-consensuses-covered $c (bcf-rest-terms $rest) $f))
           (bcf-test-consensus-covered $f $c $rest))))

;; Is no term of the formula absorbed by another one?
(= (bcf-test-antichain? $f)
   (if (== $f 𝔽)
       True
       (if (bcf-disjunction? $f)
           (and (not (bcf-covered-by-formula (bcf-rest-terms $f)
                                             (bcf-first-term $f)))
                (bcf-test-antichain? (bcf-rest-terms $f)))
           True)))

;; Are the terms of the formula sorted by @<?
(= (bcf-test-sorted? $f)
   (if (== $f 𝔽)
       True
       (if (bcf-disjunction? $f)
           (bcf-test-sorted-from (bcf-first-term $f) (bcf-rest-terms $f))
           True)))

(= (bcf-test-sorted-from $prev $rest)
   (if (== $rest 𝔽)
       True
       (if (bcf-disjunction? $rest)
           (and (@< $prev (bcf-first-term $rest))
                (bcf-test-sorted-from (bcf-first-term $rest)
                                      (bcf-rest-terms $rest)))
           (@< $prev $rest))))

;; Number of failed checks for one truth table.
(= (bcf-test-table $vars $outputs)
   (let* (($formula (bcf-primes $vars (, (bcf-test-range 0 (bcf-test-length $outputs))
                                        $outputs))))
     (#+ (bcf-test-row-failures $formula $outputs $vars 0)
         (#+ (if (bcf-test-antichain? $formula) 0 1)
             (#+ (if (bcf-test-syllogistic? $formula) 0 1)
                 (#+ (if (bcf-test-sorted? $formula) 0 1) 0))))))

;; All output lists of length $rows, in lexicographic order.
(= (bcf-test-all-tables $rows)
   (if (== $rows 0)
       (Cons Nil Nil)
       (bcf-test-append
          (bcf-test-prepend-all ⊤ (bcf-test-all-tables (#- $rows 1)))
          (bcf-test-prepend-all ⊥ (bcf-test-all-tables (#- $rows 1))))))

(= (bcf-test-prepend-all $o Nil) Nil)
(= (bcf-test-prepend-all $o (Cons $t $ts))
   (Cons (Cons $o $t) (bcf-test-prepend-all $o $ts)))

(= (bcf-test-append Nil $ys) $ys)
(= (bcf-test-append (Cons $x $xs) $ys)
   (Cons $x (bcf-test-append $xs $ys)))

;; Variables x1, ..., xn.  These names are ordered by @< for n <= 9.
(= (bcf-test-vars $n) (bcf-test-vars-from 1 $n))
(= (bcf-test-vars-from $i $n)
   (if (> $i $n)
       Nil
       (Cons (atom_concat "x" $i) (bcf-test-vars-from (#+ $i 1) $n))))

(= (bcf-test-tables $vars Nil) 0)
(= (bcf-test-tables $vars (Cons $outputs $rest))
   (#+ (bcf-test-table $vars $outputs) (bcf-test-tables $vars $rest)))

;; Every Boolean function of arity 0, 1, 2 and 3.  Arity 3 is all 256
;; functions; arity 4 would be all 65536, too many for a unit test.
!(test (bcf-test-tables (bcf-test-vars 0) (bcf-test-all-tables 1)) 0)
!(test (bcf-test-tables (bcf-test-vars 1) (bcf-test-all-tables 2)) 0)
!(test (bcf-test-tables (bcf-test-vars 2) (bcf-test-all-tables 4)) 0)
!(test (bcf-test-tables (bcf-test-vars 3) (bcf-test-all-tables 8)) 0)

;; A few larger functions: parity, majority and disjunction of four
;; variables.  These are checked against the truth table and the BCF
;; characterization, not against a hardwired formula.
(= (bcf-test-popcount $i $n)
   (if (== $n 0)
       0
       (#+ (#mod $i 2) (bcf-test-popcount (#div $i 2) (#- $n 1)))))

(= (bcf-test-parity $i $n)
   (if (== $n 0)
       False
       (if (== (#mod $i 2) 1)
           (not (bcf-test-parity (#div $i 2) (#- $n 1)))
           (bcf-test-parity (#div $i 2) (#- $n 1)))))

(= (bcf-test-majority $i $n) (> (#* 2 (bcf-test-popcount $i $n)) $n))

(= (bcf-test-parity-outputs $i $n)
   (if (== $i (pow-math 2 $n))
       Nil
       (Cons (if (bcf-test-parity $i $n) ⊤ ⊥)
             (bcf-test-parity-outputs (#+ $i 1) $n))))

(= (bcf-test-majority-outputs $i $n)
   (if (== $i (pow-math 2 $n))
       Nil
       (Cons (if (bcf-test-majority $i $n) ⊤ ⊥)
             (bcf-test-majority-outputs (#+ $i 1) $n))))

;; Disjunction of n variables: false only at minterm 0.
(= (bcf-test-disjunction-outputs $i $n)
   (if (== $i (pow-math 2 $n))
       Nil
       (Cons (if (> $i 0) ⊤ ⊥)
             (bcf-test-disjunction-outputs (#+ $i 1) $n))))

!(test (bcf-test-table (bcf-test-vars 4) (bcf-test-parity-outputs 0 4)) 0)
!(test (bcf-test-table (bcf-test-vars 4) (bcf-test-majority-outputs 0 4)) 0)
!(test (bcf-test-table (bcf-test-vars 4) (bcf-test-disjunction-outputs 0 4)) 0)

;; Parity of five variables has 16 prime implicants, one per ON
;; minterm, so this also exercises a formula with several terms.
!(test (bcf-test-table (bcf-test-vars 5) (bcf-test-parity-outputs 0 5)) 0)

;; A multiplexer: n address variables a1, ..., an and 2ⁿ data variables
;; d0, ..., d(2ⁿ-1).  The value is the data variable selected by the
;; address, so the variable list is a1, ..., an, d0, ..., d(2ⁿ-1), in
;; increasing @< order.  The variable read at minterm i is the one whose
;; position is n + (i mod 2ⁿ); its value is the (n + (i mod 2ⁿ))-th bit
;; of i.
(= (bcf-test-mux-row $i $n)
   (let* (($addr (#mod $i (pow-math 2 $n)))
          ($bit (bcf-test-bit $i (#+ $n $addr))))
     (if (== $bit 1) ⊤ ⊥)))

(= (bcf-test-mux-outputs $i $n)
   (if (== $i (pow-math 2 (#+ $n (pow-math 2 $n))))
       Nil
       (Cons (bcf-test-mux-row $i $n)
             (bcf-test-mux-outputs (#+ $i 1) $n))))

(= (bcf-test-data-vars $i $last)
   (if (> $i $last)
       Nil
       (Cons (atom_concat "d" $i)
             (bcf-test-data-vars (#+ $i 1) $last))))

(= (bcf-test-address-vars $i $n)
   (if (> $i $n)
       Nil
       (Cons (atom_concat "a" $i)
             (bcf-test-address-vars (#+ $i 1) $n))))

(= (bcf-test-mux-vars $n)
   (bcf-test-append (bcf-test-address-vars 1 $n)
                    (bcf-test-data-vars 0 (#- (pow-math 2 $n) 1))))

;; For one address bit the function is ¬a1 d0 ∨ a1 d1.  Its Blake
;; canonical form also holds the consensus term d0 d1, so it is not the
;; minimal sum: the minimal sum deletes d0 d1.
!(test (bcf-test-table (bcf-test-mux-vars 1) (bcf-test-mux-outputs 0 1)) 0)
!(test (bcf (bcf-test-mux-vars 1) (, Nil (bcf-test-mux-outputs 0 1)))
       (∨ (∧ a1 d1) (∨ (∧ d0 d1) (∧ (¬ a1) d0))))

;; Two address bits, four data wires, six variables.
!(test (bcf-test-table (bcf-test-mux-vars 2) (bcf-test-mux-outputs 0 2)) 0)
