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
;; hardcoded for arity 3.
;;
;; The truth table is represented in the following format
;;
;; (≗ map (Cons 0 ... (Cons 7 Nil)) (Cons o₀ ... (Cons o₇ Nil)))
;;
;; and the algorithm directly outputs a formula in ANF.
;;
;; For instance calling anf-mobius on a function described by the
;; truth table
;;
;; [1, 0, 1, 1, 0, 1, 1, 0]
;;
;; assuming variables x₁, x₂ and x₃, where x₁ encodes the most
;; significant bit and x₃ encodes the least significant bit, will look
;; like:
;;
;; (anf-mobius
;;  (≗ map
;;     (Cons 0 (Cons 1 (Cons 2 (Cons 3 (Cons 4 (Cons 5 (Cons 6 (Cons 7 Nil))))))))
;;     (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ (Cons ⊤ (Cons ⊤ (Cons ⊥ Nil))))))))))
;;
;; and return
;;
;; (⊻ x₁ (⊻ x₃ (⊻ 𝕋 (⊻ (∧ x₁ x₂) (⊻ (∧ x₂ x₃) (∧ x₁ (∧ x₂ x₃)))))))
;;
;; where ⊻ is XOR, or a disjoint sum.
;;
;; Note that 𝔽 can be understood as the empty ANF formula, or empty
;; cube in the sense that the corresponding cube is absent from the
;; ANF representation.

;; Base cases (hardwired for arity 3)
(= (anf-mobius (≗ map (Cons 0 Nil) (Cons ⊥ Nil))) 𝔽)
(= (anf-mobius (≗ map (Cons 0 Nil) (Cons ⊤ Nil))) 𝕋)
(= (anf-mobius (≗ map (Cons 1 Nil) (Cons ⊥ Nil))) 𝔽)
(= (anf-mobius (≗ map (Cons 1 Nil) (Cons ⊤ Nil))) x₁)
(= (anf-mobius (≗ map (Cons 2 Nil) (Cons ⊥ Nil))) 𝔽)
(= (anf-mobius (≗ map (Cons 2 Nil) (Cons ⊤ Nil))) x₂)
(= (anf-mobius (≗ map (Cons 3 Nil) (Cons ⊥ Nil))) 𝔽)
(= (anf-mobius (≗ map (Cons 3 Nil) (Cons ⊤ Nil))) (∧ x₁ x₂))
(= (anf-mobius (≗ map (Cons 4 Nil) (Cons ⊥ Nil))) 𝔽)
(= (anf-mobius (≗ map (Cons 4 Nil) (Cons ⊤ Nil))) x₃)
(= (anf-mobius (≗ map (Cons 5 Nil) (Cons ⊥ Nil))) 𝔽)
(= (anf-mobius (≗ map (Cons 5 Nil) (Cons ⊤ Nil))) (∧ x₁ x₃))
(= (anf-mobius (≗ map (Cons 6 Nil) (Cons ⊥ Nil))) 𝔽)
(= (anf-mobius (≗ map (Cons 6 Nil) (Cons ⊤ Nil))) (∧ x₂ x₃))
(= (anf-mobius (≗ map (Cons 7 Nil) (Cons ⊥ Nil))) 𝔽)
(= (anf-mobius (≗ map (Cons 7 Nil) (Cons ⊤ Nil))) (∧ x₁ (∧ x₂ x₃)))

;; Recursive steps (hardwired for arity 3)
(= (anf-mobius
    (≗ map
       (Cons $i₀ (Cons $i₁ (Cons $i₂ (Cons $i₃ (Cons $i₄ (Cons $i₅ (Cons $i₆ (Cons $i₇ Nil))))))))
       (Cons $o₀ (Cons $o₁ (Cons $o₂ (Cons $o₃ (Cons $o₄ (Cons $o₅ (Cons $o₆ (Cons $o₇ Nil))))))))))
   (let* (;; Recurse on first half
          ($anf₀ (anf-mobius
                  (≗ map
                     (Cons $i₀ (Cons $i₁ (Cons $i₂ (Cons $i₃ Nil))))
                     (Cons $o₀ (Cons $o₁ (Cons $o₂ (Cons $o₃ Nil)))))))
          ;; Recurse on second half
          ($anf₁ (anf-mobius
                  (≗ map
                     (Cons $i₄ (Cons $i₅ (Cons $i₆ (Cons $i₇ Nil))))
                     (List.zipWith xor-eval
                                   (Cons $o₀ (Cons $o₁ (Cons $o₂ (Cons $o₃ Nil))))
                                   (Cons $o₄ (Cons $o₅ (Cons $o₆ (Cons $o₇ Nil)))))))))
     ;; Concatenate $anf₀ and $anf₁
     (anf-concat $anf₀ $anf₁)))

;; Four inputs/outputs
(= (anf-mobius
    (≗ map
       (Cons $i₀ (Cons $i₁ (Cons $i₂ (Cons $i₃ Nil))))
       (Cons $o₀ (Cons $o₁ (Cons $o₂ (Cons $o₃ Nil))))))
   (let* (;; Recurse on first half
          ($anf₀ (anf-mobius
                  (≗ map
                     (Cons $i₀ (Cons $i₁ Nil))
                     (Cons $o₀ (Cons $o₁ Nil)))))
          ;; Recurse on second half
          ($anf₁ (anf-mobius
                  (≗ map
                     (Cons $i₂ (Cons $i₃ Nil))
                     (List.zipWith xor-eval
                                   (Cons $o₀ (Cons $o₁ Nil))
                                   (Cons $o₂ (Cons $o₃ Nil)))))))
     ;; Concatenate $anf₀ and $anf₁
     (anf-concat $anf₀ $anf₁)))

;; Two inputs/outputs
(= (anf-mobius
    (≗ map
       (Cons $i₀ (Cons $i₁ Nil))
       (Cons $o₀ (Cons $o₁ Nil))))
   (let* (;; Recurse on first half
          ($anf₀ (anf-mobius
                  (≗ map
                     (Cons $i₀ Nil)
                     (Cons $o₀ Nil))))
          ;; Recurse on second half
          ($anf₁ (anf-mobius
                  (≗ map
                     (Cons $i₁ Nil)
                     (List.zipWith xor-eval
                                   (Cons $o₀ Nil)
                                   (Cons $o₁ Nil))))))
     ;; Concatenate $anf₀ and $anf₁
     (anf-concat $anf₀ $anf₁)))
