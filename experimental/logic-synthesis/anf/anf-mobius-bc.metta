;; Like anf-mobius.metta but framed as reasoning.

;; Disable co-unification
!(translatePredicate (set_prolog_flag occurs_check True))

;; Import anf-mobius.metta
!(import! &self ./anf-mobius.metta)

;;;;;;;;;;;;;;;;;;;;;;
;; Budget Structure ;;
;;;;;;;;;;;;;;;;;;;;;;

;; Define budget type and constructors for inference control
;;
;; bc takes a budget structure in argument for instance control.  It
;; also returns, alongside the answer, the budget structure with the
;; *remaining* budgets after the answer:
;;
;; (, (MkBudget $size $depth) $answer)
;;
;; A proof consumes one unit of size per symbol, and one unit of depth
;; per inference step depth, except products (`,`) which consume no
;; depth so that conjunctions of queries keep a balanced depth budget.
(: Budget Type)
(: MkBudget (-> Number                 ; Size budget
                Number                 ; Depth budget
                Budget))

;;;;;;;;;;;;;;;;;;;;;;
;; Backward Chainer ;;
;;;;;;;;;;;;;;;;;;;;;;

;; ;; Type signature
;; (: bc (-> $a                     ; Axiom base
;;           $b                     ; Rule base
;;           Budget                 ; Budget
;;           $c                     ; Query
;;           (, Budget $c)))        ; Remaining budget and answer

;; Generic base case
(= (bc $ab (MkBudget $size $depth) (: $x $a))
   (trace! (👁 bc [base] $ab (MkBudget $size $depth) (: $x $a))
   (if (and (<= 1 $size) (<= 1 $depth))
       ;; Look for $x within the axiom base
       (match $ab (: $x $a) (, (MkBudget (- $size 1) (- $depth 1)) (: $x $a)))
       (empty)))
   )

;; Specialized base cases

;; The map of anything on Nil evaluates to Nil
(= (bc $ab (MkBudget $size $depth) (: aen (≗ map $f Nil Nil)))
   (trace! (👁 bc [base-aen] $ab (MkBudget $size $depth) (: aen (≗ map $f Nil Nil)))
   (if (and (<= 1 $size) (<= 1 $depth))
       (, (MkBudget (- $size 1) (- $depth 1)) (: aen (≗ map $f Nil Nil)))
       (empty)))
   )

;; 𝔽 evaluates to ⊥
(= (bc $ab (MkBudget $size $depth) (: feb (≗ 𝔽 $i ⊥)))
   (trace! (👁 bc [base-feb] $ab (MkBudget $size $depth) (: feb (≗ 𝔽 $i ⊥)))
   (if (and (<= 1 $size) (<= 1 $depth))
       (, (MkBudget (- $size 1) (- $depth 1))
          (: feb (≗ 𝔽 $i ⊥)))
       (empty)))
   )

;; 𝕋 evaluates to ⊤
(= (bc $ab (MkBudget $size $depth) (: tet (≗ 𝕋 $i ⊤)))
   (trace! (👁 bc [base-tet] $ab (MkBudget $size $depth) (: tet (≗ 𝕋 $i ⊤)))
   (if (and (<= 1 $size) (<= 1 $depth))
       (, (MkBudget (- $size 1) (- $depth 1))
          (: tet (≗ 𝕋 $i ⊤)))
       (empty)))
   )

;; Specialized recursive steps

;; Exclusive disjunction evaluation.  The query
;;
;; (≗ map (⊻ $f $g) $xs $ys)
;;
;; means that (map (⊻ $f $g) $xs) evaluates to $ys.  The premises are
;;
;; (≗ map $f (first-half $xs) (first-half $ys))
;; (≗ map $g (second-half $xs) (zipWith xor-eval (first-half $ys) (second-half $ys)))
;;
;; Additionally the rule makes sure that (⊻ $f $g) is in ANF.
;;
;; rede stands for Recursive Exclusive Disjunction Evaluation.
(= (bc $ab (MkBudget $size $depth)
       (: (rede $fprf $gprf)
          (≗ map
             (⊻ $f $g)
             (Cons $i₀ (Cons $i₁ $is))
             (Cons $o₀ (Cons $o₁ $os)))))
   (trace! (👁 bc [rede] $ab (MkBudget $size $depth)
              (: (rede $fprf $gprf)
                 (≗ map
                    (⊻ $f $g)
                    (Cons $i₀ (Cons $i₁ $is))
                    (Cons $o₀ (Cons $o₁ $os)))))
   (if (and (<= 3 $size) (<= 2 $depth))
       (let* (;; Split inputs and outputs in two halves
              ($ins₀ (Cons $i₀ (anf-evens $is)))
              ($ins₁ (Cons $i₁ (anf-odds $is)))
              ($outs₀ (Cons $o₀ (anf-evens $os)))
              ($outs₁ (Cons $o₁ (anf-odds $os)))
              ($outs₂ (List.zipWith xor-eval $outs₀ $outs₁))
              ;; Recurse on first premise
              ((, (MkBudget $fsize $fdepth) (: $fprf (≗ map $f $ins₀ $outs₀)))
               (bc $ab
                   (MkBudget (- $size 2) $depth)
                   (: $fprf (≗ map $f $ins₀ $outs₀))))
              ;; Make sure $f is in first level algebraic normal form
              (True (isFstLevelInductiveANF $f))
              ;; Recure on second premise
              ((, (MkBudget $gsize $gdepth) (: $gprf (≗ map $g $ins₁ $outs₂)))
               (bc $ab
                   (MkBudget (+ $fsize 1) (- $depth 1))
                   (: $gprf (≗ map $g $ins₁ $outs₂))))
              ;; Make sure that (⊻ $f $g) is in algebraic normal form,
              (True (isInductiveANF (⊻ $f $g))))
         ;; Build conclusion
         (, (MkBudget $gsize $gdepth)
            (: (rede $fprf $gprf) (≗ map
                                     (⊻ $f $g)
                                     (Cons $i₀ (Cons $i₁ $is))
                                     (Cons $o₀ (Cons $o₁ $os))))))
       ;; Not enough budget
       (empty)))
   )

;; ;; Recurse on right Input and Output (left is 𝔽) .  The query
;; ;;
;; ;; (≗ map $g $xs $ys)
;; ;;
;; ;; means that (map $g $xs) evaluates to $ys.  The premises are
;; ;;
;; ;; (≗ map 𝔽 (first-half $xs) (first-half $ys))
;; ;; (≗ map $g (second-half $xs) (second-half $ys))
;; ;;
;; ;; rlio stands for recursive on left input output.
;; (= (bc $ab (MkBudget $size $depth)
;;        (: (rlio $fprf $gprf)
;;           (≗ map $g (Cons $i₀ (Cons $i₁ $is)) (Cons ⊥ (Cons $o₁ $os)))))
;;    (if (and (<= 3 $size) (<= 2 $depth))
;;        (let* (;; Split inputs and outputs in two halves
;;               ($ins₀ (Cons $i₀ (anf-evens $is)))
;;               ($ins₁ (Cons $i₁ (anf-odds $is)))
;;               ($outs₀ (Cons ⊥ (anf-evens $os)))
;;               ($outs₁ (Cons $o₁ (anf-odds $os)))
;;               ;; Recurse on first premise
;;               ((, (MkBudget $fsize $fdepth) (: $fprf (≗ map 𝔽 $ins₀ $outs₀)))
;;                (bc $ab
;;                    (MkBudget (- $size 2) $depth)
;;                    (: $fprf (≗ map 𝔽 $ins₀ $outs₀))))
;;               ;; Recure on second premise
;;               ((, (MkBudget $gsize $gdepth) (: $gprf (≗ map $g $ins₁ $outs₁)))
;;                (bc $ab
;;                    (MkBudget (+ $fsize 1) (- $depth 1))
;;                    (: $gprf (≗ map $g $ins₁ $outs₁))))
;;          ;; Build conclusion
;;          (, (MkBudget $gsize $gdepth)
;;             (: (rlio $fprf $gprf) (≗ map
;;                                      $g
;;                                      (Cons $i₀ (Cons $i₁ $is))
;;                                      (Cons ⊥ (Cons $o₁ $os)))))))
;;        ;; Not enough budget
;;        (empty)))

;; ;; NEXT: make symmetric rule, where 𝔽 is on the second half

;; $f recurse on intput and output.
;;
;; (≗ map $f (Cons $x $xs) (Cons $y $ys))
;;
;; The premises are
;;
;; (≗ $f $x $y)
;; (≗ map $f $xs $ys)
;;
;; rio stands for Recursive Input Output
(= (bc $ab (MkBudget $size $depth)
       (: (rio $xprf $xsprf) (≗ map $f (Cons $x $xs) (Cons $y $ys))))
   (trace! (👁 bc [rio] $ab (MkBudget $size $depth)
              (: (rio $xprf $xsprf) (≗ map $f (Cons $x $xs) (Cons $y $ys))))
   (if (and (<= 3 $size) (<= 2 $depth))
       (let* (;; Recurse on first premise
              ((, (MkBudget $xsize $xdepth) (: $xprf (≗ $f $x $y)))
               (bc $ab
                   (MkBudget (- $size 2) $depth)
                   (: $xprf (≗ $f $x $y))))
              ;; Recure on second premise
              ((, (MkBudget $xssize $xsdepth) (: $xsprf (≗ map $f $xs $ys)))
               (bc $ab
                   (MkBudget (+ $xsize 1) (- $depth 1))
                   (: $xsprf (≗ map $f $xs $ys)))))
         ;; Build conclusion
         (, (MkBudget $xssize $xsdepth)
            (: (rio $xprf $xsprf) (≗ map $f (Cons $x $xs) (Cons $y $ys)))))
       ;; Not enough budget
       (empty)))
   )
