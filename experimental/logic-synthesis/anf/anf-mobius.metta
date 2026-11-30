;; Infer formula in ANF matching a particular truth table using the
;; Möbius transform.

;; Disable co-unification
!(translatePredicate (set_prolog_flag occurs_check True))

;; Import anf.metta
!(import! &self ./anf.metta)

;; ;; List
;; (: List (-> $a Type))
;; (: Nil (List $a))
;; (: Cons (-> $a (List $a) (List $a)))

;; List.map
;; (: List.map (-> (-> $a $b) (List $a) (List $b)))
(= (List.map $f Nil) Nil)
(= (List.map $f (Cons $x $xs)) (Cons ($f $x) (List.map $f $xs)))

;; List.zipWith
;; (: List.zipWith (-> (-> $a $b $c) (List $a) (List $b) (List $c)))
(= (List.zipWith $f Nil Nil) Nil)
(= (List.zipWith $f (Cons $x $xs) (Cons $y $ys))
   (Cons ($f $x $y) (List.zipWith $f $xs $ys)))

;; XOR evaluator
(= (xor-eval ⊥ ⊥) ⊥)
(= (xor-eval ⊥ ⊤) ⊤)
(= (xor-eval ⊤ ⊥) ⊤)
(= (xor-eval ⊤ ⊤) ⊥)

;; Concatenate two formulae $f and $g in ANF into a formula in ANF,
;; assuming both $f and $g have distinct cubes.  Also, the order in
;; which cubes appear in the disjoint sum must follow the
;; standard-order comparison @<.
;;
;; 𝔽 (the ANF with no cube at all) is the neutral element: concatenating
;; any formula $f with 𝔽 results into $f, and concatenating 𝔽 with
;; itself results into 𝔽.  So (Formula, anf-concat, 𝔽) behaves as an
;; elementary abelian 2-group: 𝔽 is the identity and every formula is
;; its own inverse, i.e. (anf-concat $f $f) = 𝔽.
(= (anf-concat $f $g)
   (let* (;; 𝔽 is the empty formula.
          ($fNull (== $f 𝔽))
          ($gNull (== $g 𝔽)))
     (if $fNull
         ;; 𝔽 ⊻ 𝔽 = 𝔽, 𝔽 ⊻ $g = $g
         (if $gNull 𝔽 $g)
         (if $gNull
             ;; $f ⊻ 𝔽 = $f
             $f
             ;; Both operands have at least one cube.  Split each into
             ;; its first cube and the rest.  A lone cube (which may
             ;; itself be a conjunction, hence the test on ⊻ rather
             ;; than on is-expr) has 𝔽 as rest.
             (let* (($cf (if (isExclusiveDisjunction $f) (getFstArg $f) $f))
                    ($rf (if (isExclusiveDisjunction $f) (getSndArg $f) 𝔽))
                    ($cg (if (isExclusiveDisjunction $g) (getFstArg $g) $g))
                    ($rg (if (isExclusiveDisjunction $g) (getSndArg $g) 𝔽)))
               (if (== $cf $cg)
                   ;; Same cube on both sides: x ⊻ x = 0, drop it.
                   (anf-concat $rf $rg)
                   (if (@< $cf $cg)
                       ;; $cf is the smallest cube, emit it first.
                       (let* (($r (anf-concat $rf $g)))
                         (if (== $r 𝔽) $cf (⊻ $cf $r)))
                       ;; $cg is the smallest cube, emit it first.
                       (let* (($r (anf-concat $f $rg)))
                         (if (== $r 𝔽) $cg (⊻ $cg $r))))))))))

;; Implement Möbius transform with a recursive algorithm, for now
;; hardcoded for arity 3 (the truth table is halved down to a single
;; point: 8, 4, 2 and then 1 entries).
;;
;; The variables are given as a list of symbols.  The first variable of
;; the list stands for the least significant bit of the indices, the
;; last one for the most significant bit.  They are assumed to be
;; ordered by @<, so that the cubes of the resulting ANF come out
;; @<-ordered as well.
;;
;; The truth table is represented in the following format
;;
;; (≗ map (Cons 0 ... (Cons 7 Nil)) (Cons o₀ ... (Cons o₇ Nil)))
;;
;; and the algorithm directly outputs a formula in ANF.
;;
;; For instance calling anf-mobius on the variables x₁, x₂ and x₃ and
;; the function described by the truth table
;;
;; [1, 0, 1, 1, 0, 1, 1, 0]
;;
;; where x₁ encodes the least significant bit and x₃ the most
;; significant one, will look like:
;;
;; (anf-mobius
;;  (Cons x₁ (Cons x₂ (Cons x₃ Nil)))
;;  (≗ map
;;     (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 Nil))))))))
;;     (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ Nil))))))))))
;;
;; and return
;;
;; (⊻ x₁ (⊻ x₃ (⊻ 𝕋 (⊻ (∧ x₁ x₂) (⊻ (∧ x₁ (∧ x₂ x₃)) (∧ x₂ x₃))))))
;;
;; where ⊻ is XOR, or a disjoint sum.
;;
;; Note that 𝔽 can be understood as the empty ANF formula: no cube at
;; all, in the sense that every cube is absent from the ANF
;; representation.

;; Cube selected by the bits of the index $i: the conjunction of the
;; variables of $vars whose position in the list is a set bit of $i,
;; position 0 standing for the least significant bit.  Index 0 selects
;; the empty cube, that is the constant 𝕋.
(= (anf-cube $i Nil) 𝕋)
(= (anf-cube $i (Cons $v $vs))
   (if (== (#mod $i 2) 1)
       (anf-conjoin $v (anf-cube (#div $i 2) $vs))
       (anf-cube (#div $i 2) $vs)))

;; Conjoin $v in front of the cube $c, which may be the empty cube 𝕋,
;; in which case $v stands alone rather than being conjoined to 𝕋.
(= (anf-conjoin $v $c)
   (if (isTruePredicate $c) $v (∧ $v $c)))

;; Base case (independently of the arity): a truth table holding a
;; single point.  The only possibly non-zero coefficient is then the
;; one of the cube selected by that point's index.
(= (anf-mobius $vars (≗ map (Cons $i Nil) (Cons ⊥ Nil))) 𝔽)
(= (anf-mobius $vars (≗ map (Cons $i Nil) (Cons ⊤ Nil))) (anf-cube $i $vars))

;; Recursive steps (hardwired for arity 3)
(= (anf-mobius $vars
    (≗ map
       (Cons $i₀ (Cons $i₁ (Cons $i₂ (Cons $i₃ (Cons $i₄ (Cons $i₅ (Cons $i₆ (Cons $i₇ Nil))))))))
       (Cons $o₀ (Cons $o₁ (Cons $o₂ (Cons $o₃ (Cons $o₄ (Cons $o₅ (Cons $o₆ (Cons $o₇ Nil))))))))))
   (let* (;; Recurse on first half
          ($anf₀ (anf-mobius $vars
                  (≗ map
                     (Cons $i₀ (Cons $i₁ (Cons $i₂ (Cons $i₃ Nil))))
                     (Cons $o₀ (Cons $o₁ (Cons $o₂ (Cons $o₃ Nil)))))))
          ;; Recurse on second half
          ($anf₁ (anf-mobius $vars
                  (≗ map
                     (Cons $i₄ (Cons $i₅ (Cons $i₆ (Cons $i₇ Nil))))
                     (List.zipWith xor-eval
                                   (Cons $o₀ (Cons $o₁ (Cons $o₂ (Cons $o₃ Nil))))
                                   (Cons $o₄ (Cons $o₅ (Cons $o₆ (Cons $o₇ Nil)))))))))
     ;; Concatenate $anf₀ and $anf₁
     (anf-concat $anf₀ $anf₁)))

;; Four inputs/outputs
(= (anf-mobius $vars
    (≗ map
       (Cons $i₀ (Cons $i₁ (Cons $i₂ (Cons $i₃ Nil))))
       (Cons $o₀ (Cons $o₁ (Cons $o₂ (Cons $o₃ Nil))))))
   (let* (;; Recurse on first half
          ($anf₀ (anf-mobius $vars
                  (≗ map
                     (Cons $i₀ (Cons $i₁ Nil))
                     (Cons $o₀ (Cons $o₁ Nil)))))
          ;; Recurse on second half
          ($anf₁ (anf-mobius $vars
                  (≗ map
                     (Cons $i₂ (Cons $i₃ Nil))
                     (List.zipWith xor-eval
                                   (Cons $o₀ (Cons $o₁ Nil))
                                   (Cons $o₂ (Cons $o₃ Nil)))))))
     ;; Concatenate $anf₀ and $anf₁
     (anf-concat $anf₀ $anf₁)))

;; Two inputs/outputs
(= (anf-mobius $vars
    (≗ map
       (Cons $i₀ (Cons $i₁ Nil))
       (Cons $o₀ (Cons $o₁ Nil))))
   (let* (;; Recurse on first half
          ($anf₀ (anf-mobius $vars
                  (≗ map
                     (Cons $i₀ Nil)
                     (Cons $o₀ Nil))))
          ;; Recurse on second half
          ($anf₁ (anf-mobius $vars
                  (≗ map
                     (Cons $i₁ Nil)
                     (List.zipWith xor-eval
                                   (Cons $o₀ Nil)
                                   (Cons $o₁ Nil))))))
     ;; Concatenate $anf₀ and $anf₁
     (anf-concat $anf₀ $anf₁)))
