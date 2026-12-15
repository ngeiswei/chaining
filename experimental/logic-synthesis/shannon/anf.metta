;; ANF specialization of the generic Shannon recursion
;; ===================================================
;;
;; The Möbius transform computes the algebraic normal form.  Its Shannon
;; step can be written in the deferred (result-side) form used by the BCF
;; algorithm:
;;
;;   A0 = ANF(f[x := 0])
;;   A1 = ANF(f[x := 1])
;;   ANF(f) = A0 ⊻ x·(A0 ⊻ A1)
;;
;; This is the same transform as
;;
;;   A0 ⊻ x·ANF(f0 ⊻ f1)
;;
;; because ANF is linear over GF(2): ANF(f0 ⊻ f1) = A0 ⊻ A1.  The table
;; is therefore never modified before the recursive call; the XOR is a
;; compensatory operation on the two returned formulas.  That is what
;; makes this look like the BCF combine.
;;
;; The formula representation is the same as in anf-mobius.metta:
;;
;;   𝔽                     false, the empty exclusive sum
;;   𝕋                     true, the empty conjunction
;;   $v                     a positive literal
;;   (∧ $l $c)              a cube, right-associated, literals ordered
;;   (⊻ $c $f)              exclusive disjunction, right-associated,
;;                          cubes in increasing @< order
;;
;; Only positive literals occur.  Cubes are kept sorted by @<, and
;; anf-concat merges two sorted formulas while cancelling equal cubes.
;;
;; The generic recursion is in shannon.metta.  The ANF formula operations
;; are restated locally on purpose: anf-mobius.metta imports a Prolog
;; helper by a working-directory-relative path, which does not resolve
;; when the file is loaded from this sibling folder.

!(import! &self ./shannon.metta)

;; Is the formula an exclusive disjunction?
(= (anf-xor? $f)
   (if (is-expr $f)
       (case (car-atom $f)
         ((⊻ True)
          ($else False)))
       False))

;; The first and remaining terms of an exclusive disjunction.
(= (anf-xor-fst (⊻ $c $f)) $c)
(= (anf-xor-snd (⊻ $c $f)) $f)

;; Conjoin a variable to a cube.  Conjoining to 𝕋 gives the variable.
(= (anf-conjoin $v $c)
   (if (== $c 𝕋)
       $v
       (∧ $v $c)))

;; Exclusive sum (XOR) of two ANF formulas.  Equal cubes cancel; the
;; result stays sorted by @<.  This is the ⊕ of the ANF vector space.
(= (anf-concat $f $g)
   (let* (($fNull (== $f 𝔽))
          ($gNull (== $g 𝔽)))
     (if $fNull
         (if $gNull 𝔽 $g)
         (if $gNull
             $f
             (let* (($cf (if (anf-xor? $f) (anf-xor-fst $f) $f))
                    ($rf (if (anf-xor? $f) (anf-xor-snd $f) 𝔽))
                    ($cg (if (anf-xor? $g) (anf-xor-fst $g) $g))
                    ($rg (if (anf-xor? $g) (anf-xor-snd $g) 𝔽)))
               (if (== $cf $cg)
                   ;; The same cube on both sides: x ⊻ x = 0.
                   (anf-concat $rf $rg)
                   (if (@< $cf $cg)
                       (let* (($r (anf-concat $rf $g)))
                         (if (== $r 𝔽) $cf (⊻ $cf $r)))
                       (let* (($r (anf-concat $f $rg)))
                         (if (== $r 𝔽) $cg (⊻ $cg $r))))))))))

;; Multiply a formula by the variable $v: conjoin $v to every cube.
;; Multiplication distributes over ⊻, and $v is a fresh variable, so it
;; is simply checked at the front of each cube.
(= (anf-prefix $v $f)
   (if (== $f 𝔽)
       𝔽
       (if (anf-xor? $f)
           ;; Insert the prefixed first cube into the sorted prefixed
           ;; remainder.  Using anf-concat rather than a bare ⊻ keeps the
           ;; terms in @< order: prefixing turns a term into a cube whose
           ;; position among its siblings can change (𝕋 becomes the atom
           ;; $v, while a cube becomes a conjunction).
           (anf-concat (anf-conjoin $v (anf-xor-fst $f))
                       (anf-prefix $v (anf-xor-snd $f)))
           (anf-conjoin $v $f))))

;; The deferred Möbius combine:
;;
;;   A0 ⊻ x·(A0 ⊻ A1)
;;
;; The second recursive result is not modified before recursion; the
;; compensatory XOR A0 ⊻ A1 is applied afterwards, exactly as the BCF
;; combine applies its product/absorption after the two recursive calls.
(= (anf-combine $v $f₀ $f₁)
   (anf-concat $f₀
               (anf-prefix $v (anf-concat $f₀ $f₁))))

;; Public ANF instantiation of the generic Shannon recursion.
;; The truth table has the same shape as elsewhere in the repository:
;; (,(indices) (outputs)).
(= (anf-shannon $vars (, $indices $outputs))
   (shannon $vars $outputs anf-combine 𝕋 𝔽))
