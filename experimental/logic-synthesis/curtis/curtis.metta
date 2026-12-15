;; Minimal factored forms by recursive Ashenhurst/Curtis decomposition
;; ====================================================================
;;
;; A factored form is represented with ∧, ∨, ¬ and constants:
;;
;;   𝔽, 𝕋                 constants (zero literals)
;;   $x, (¬ $x)            literals (one literal each)
;;   (∧ $a $b), (∨ $a $b)  binary gates
;;
;; The cost is the number of variable occurrences (literals).  Negation
;; of a formula does not add a literal; it is a gate applied to the same
;; occurrences.
;;
;; The decomposition is the disjoint Ashenhurst form.  For a function f
;; over variables X, choose a non-empty proper bound set B and let
;; F = X \ B.  For every assignment β to B, form the cofactor
;;
;;   g_β(F) = f(β, F)
;;
;; Group equal cofactors into ν classes.  With k = ceil(log2 ν), encode
;; the class of β by k bits G(B), and let H(k, F) be the cofactor of that
;; class.  Then
;;
;;   f(B, F) = H(G(B), F)
;;
;; The search enumerates every non-empty proper bound set and every
;; injective assignment of k-bit codes to the ν classes.  It recursively
;; factors the G bits and H, substitutes G into H, and compares the
;; literal count with a direct DNF and the direct BCF implementation.
;;
;; It also searches two-block bi-decompositions with a shared variable
;; set: f = g op h for op in {∨, ∧}.  For each ternary partition
;; (shared / G-only / H-only), the G side is the maximal implicant or
;; side is the maximal implicant and the H side is the residual, with don't-care entries
;; where the G side already makes the output true.  All completions of
;; those don't-care entries are factored and the cheapest is kept.
;; AND is obtained by applying the OR construction to the complement.
;;
;; This is exact within that finite Ashenhurst + two-block bi-decomposition
;; search space plus the DNF/BCF upper bounds.  It is not full k-block
;; Curtis decomposition, not a global factored-form minimizer over all
;; algebraic factorizations, and it does not accept user-specified
;; don't-cares.  There is no sharing or memoization.  It is intended for
;; small functions and for studying the decomposition principle.
;;
;; A decomposition is used only when k < |B|: then H has fewer variables
;; than f, and both recursive calls are on strictly smaller variable
;; sets.  With k = |B| the decomposition is the identity encoding of B
;; and would not reduce the problem.

!(import! &self ../bcf/bcf.metta)

;; Basic lists and integers
;; -------------------------
(= (curtis-first (Cons $x $xs)) $x)
(= (curtis-rest (Cons $x $xs)) $xs)

(= (curtis-nth $i $xs)
   (if (== $i 0)
       (curtis-first $xs)
       (curtis-nth (#- $i 1) (curtis-rest $xs))))

(= (curtis-length Nil) 0)
(= (curtis-length (Cons $x $xs)) (#+ 1 (curtis-length $xs)))

(= (curtis-append Nil $ys) $ys)
(= (curtis-append (Cons $x $xs) $ys)
   (Cons $x (curtis-append $xs $ys)))

(= (curtis-range $i $n)
   (if (> $i $n)
       Nil
       (Cons $i (curtis-range (#+ $i 1) $n))))

(= (curtis-bit $i $k)
   (#mod (#div $i (pow-math 2 $k)) 2))

(= (curtis-popcount $i)
   (if (== $i 0)
       0
       (#+ (#mod $i 2) (curtis-popcount (#div $i 2)))))

(= (curtis-log2up $n $p $k)
   (if (>= $p $n)
       $k
       (curtis-log2up $n (#* 2 $p) (#+ $k 1))))

;; Formula cost and substitution
;; -----------------------------
(= (curtis-neg-arg (¬ $x)) $x)
(= (curtis-and-fst (∧ $a $b)) $a)
(= (curtis-and-snd (∧ $a $b)) $b)
(= (curtis-or-fst (∨ $a $b)) $a)
(= (curtis-or-snd (∨ $a $b)) $b)

(= (curtis-literal-count $f)
   (if (== $f 𝔽)
       0
       (if (== $f 𝕋)
           0
           (if (is-expr $f)
               (case (car-atom $f)
                 ((∧ (#+ (curtis-literal-count (curtis-and-fst $f))
                         (curtis-literal-count (curtis-and-snd $f))))
                  (∨ (#+ (curtis-literal-count (curtis-or-fst $f))
                         (curtis-literal-count (curtis-or-snd $f))))
                  (¬ (curtis-literal-count (curtis-neg-arg $f)))
                  ($else 1)))
               1))))

;; Association list of code-variable substitutions.
(= (curtis-map-get $key Nil) None)
(= (curtis-map-get $key (Cons $entry $rest))
   (if (== $key (curtis-pair-fst $entry))
       (Some (curtis-pair-snd $entry))
       (curtis-map-get $key $rest)))
(= (curtis-some-value (Some $x)) $x)

(= (curtis-lookup-subst $v $map)
   (let* (($hit (curtis-map-get $v $map)))
     (if (== $hit None)
         $v
         (curtis-some-value $hit))))

(= (curtis-subst $f $map)
   (if (is-expr $f)
       (case (car-atom $f)
         ((∧ (∧ (curtis-subst (curtis-and-fst $f) $map)
                (curtis-subst (curtis-and-snd $f) $map)))
          (∨ (∨ (curtis-subst (curtis-or-fst $f) $map)
                (curtis-subst (curtis-or-snd $f) $map)))
          (¬ (¬ (curtis-subst (curtis-neg-arg $f) $map)))
          ($else $f)))
       (curtis-lookup-subst $f $map)))

;; Variable sorting and permutation, for using the direct BCF
;; implementation as a better upper bound even when the factor variables
;; are not in @< order.
(= (curtis-insert-var $v Nil) (Cons $v Nil))
(= (curtis-insert-var $v (Cons $x $xs))
   (if (@< $v $x)
       (Cons $v (Cons $x $xs))
       (Cons $x (curtis-insert-var $v $xs))))

(= (curtis-sort-vars $xs) (curtis-sort-vars-acc $xs Nil))
(= (curtis-sort-vars-acc Nil $acc) $acc)
(= (curtis-sort-vars-acc (Cons $x $xs) $acc)
   (curtis-sort-vars-acc $xs (curtis-insert-var $x $acc)))

(= (curtis-var-index $v $vars $i)
   (if (== $vars Nil)
       -1
       (if (== $v (curtis-first $vars))
           $i
           (curtis-var-index $v (curtis-rest $vars) (#+ $i 1)))))

(= (curtis-original-index $new-vars $old-vars $i $j)
   (if (== $new-vars Nil)
       0
       (#+ (#* (curtis-bit $i $j)
               (pow-math 2 (curtis-var-index
                             (curtis-first $new-vars) $old-vars 0)))
           (curtis-original-index (curtis-rest $new-vars)
                                  $old-vars $i (#+ $j 1)))))

(= (curtis-permute-outputs $old-vars $new-vars $outputs $i)
   (if (== $i (pow-math 2 (curtis-length $old-vars)))
       Nil
       (Cons (curtis-nth
               (curtis-original-index $new-vars $old-vars $i 0)
               $outputs)
             (curtis-permute-outputs $old-vars $new-vars $outputs
                                     (#+ $i 1)))))

(= (curtis-bcf-candidate $vars $outputs)
   (let* (($sorted (curtis-sort-vars $vars))
          ($permuted (curtis-permute-outputs $vars $sorted $outputs 0))
          ($formula (bcf $sorted
                         (, (curtis-range 0 (#- (curtis-length $outputs) 1))
                            $permuted))))
     (, (curtis-literal-count $formula) $formula)))

;; Direct DNF baseline
;; -------------------
(= (curtis-constant-formula $outputs)
   (if (curtis-all-true? $outputs)
       𝕋
       (if (curtis-all-false? $outputs)
           𝔽
           None)))

(= (curtis-all-true? Nil) True)
(= (curtis-all-true? (Cons $o $os))
   (if (== $o ⊤) (curtis-all-true? $os) False))

(= (curtis-all-false? Nil) True)
(= (curtis-all-false? (Cons $o $os))
   (if (== $o ⊥) (curtis-all-false? $os) False))

(= (curtis-conjoin-literal $l $c)
   (if (== $c 𝕋) $l (∧ $l $c)))

(= (curtis-minterm $vars $i)
   (if (== $vars Nil)
       𝕋
       (let* (($v (curtis-first $vars))
              ($vs (curtis-rest $vars))
              ($l (if (== (curtis-bit $i 0) 1) $v (¬ $v)))
              ($c (curtis-minterm $vs (#div $i 2))))
         (curtis-conjoin-literal $l $c))))

(= (curtis-disjoin-cubes Nil) 𝔽)
(= (curtis-disjoin-cubes (Cons $c Nil)) $c)
(= (curtis-disjoin-cubes (Cons $c (Cons $d $ds)))
   (∨ $c (curtis-disjoin-cubes (Cons $d $ds))))

(= (curtis-dnf-cubes $vars $outputs $i)
   (if (== $outputs Nil)
       Nil
       (curtis-append
          (if (== (curtis-first $outputs) ⊤)
              (Cons (curtis-minterm $vars $i) Nil)
              Nil)
          (curtis-dnf-cubes $vars (curtis-rest $outputs) (#+ $i 1)))))

(= (curtis-direct-formula $vars $outputs)
   (curtis-disjoin-cubes (curtis-dnf-cubes $vars $outputs 0)))

;; Cofactor chart
;; -------------
;; Variables are ordered; bit j of a minterm index is the j-th variable.
;; For a bound mask, a beta (bound assignment) and a phi (free
;; assignment), this reconstructs the original minterm index.
(= (curtis-index $p $n $mask $beta $phi $bi $fi)
   (if (== $p $n)
       0
       (let* (($bound (== (curtis-bit $mask $p) 1)))
         (#+ (#* (if $bound
                     (curtis-bit $beta $bi)
                     (curtis-bit $phi $fi))
                 (pow-math 2 $p))
             (curtis-index (#+ $p 1) $n $mask $beta $phi
                           (if $bound (#+ $bi 1) $bi)
                           (if $bound $fi (#+ $fi 1)))))))

(= (curtis-cofactor-row $mask $n $outputs $beta $m $phi)
   (if (== $phi (pow-math 2 $m))
       Nil
       (Cons (curtis-nth
               (curtis-index 0 $n $mask $beta $phi 0 0)
               $outputs)
             (curtis-cofactor-row $mask $n $outputs $beta $m (#+ $phi 1)))))

(= (curtis-cofactors $mask $n $outputs $beta $b $m)
   (if (== $beta (pow-math 2 $b))
       Nil
       (Cons (curtis-cofactor-row $mask $n $outputs $beta $m 0)
             (curtis-cofactors $mask $n $outputs (#+ $beta 1) $b $m))))

;; Group equal cofactors into classes.
(= (curtis-class-index $x $classes $i)
   (if (== $classes Nil)
       -1
       (if (== $x (curtis-first $classes))
           $i
           (curtis-class-index $x (curtis-rest $classes) (#+ $i 1)))))

(= (curtis-classify $cofactors $classes $labels)
   (if (== $cofactors Nil)
       (, $classes $labels)
       (let* (($c (curtis-first $cofactors))
              ($idx (curtis-class-index $c $classes 0)))
         (if (== $idx -1)
             (let* (($nu (curtis-length $classes)))
               (curtis-classify
                  (curtis-rest $cofactors)
                  (curtis-append $classes (Cons $c Nil))
                  (curtis-append $labels (Cons $nu Nil))))
             (curtis-classify
                (curtis-rest $cofactors)
                $classes
                (curtis-append $labels (Cons $idx Nil)))))))

;; Ordered selections of ν distinct codes from 0..2^k-1.
(= (curtis-prefix-codes $x Nil) Nil)
(= (curtis-prefix-codes $x (Cons $ys $yss))
   (Cons (Cons $x $ys) (curtis-prefix-codes $x $yss)))

(= (curtis-remove $x Nil) Nil)
(= (curtis-remove $x (Cons $y $ys))
   (if (== $x $y)
       (curtis-remove $x $ys)
       (Cons $y (curtis-remove $x $ys))))

(= (curtis-select-codes $available $nu)
   (if (== $nu 0)
       (Cons Nil Nil)
       (curtis-select-each $available $nu)))

(= (curtis-select-each $available $nu)
   (if (== $available Nil)
       Nil
       (let* (($x (curtis-first $available))
              ($rest (curtis-rest $available)))
         (curtis-append
            (curtis-prefix-codes
               $x
               (curtis-select-codes (curtis-remove $x $available) (#- $nu 1)))
            (curtis-select-each $rest $nu)))))

(= (curtis-code-vars $k) (curtis-code-vars-from 1 $k))
(= (curtis-code-vars-from $i $k)
   (if (> $i $k)
       Nil
       (Cons (atom_concat "g" $i) (curtis-code-vars-from (#+ $i 1) $k))))

(= (curtis-beta-codes $labels $codes)
   (if (== $labels Nil)
       Nil
       (Cons (curtis-nth (curtis-first $labels) $codes)
             (curtis-beta-codes (curtis-rest $labels) $codes))))

(= (curtis-g-outputs $bit $beta-codes)
   (if (== $beta-codes Nil)
       Nil
       (Cons (if (== (curtis-bit (curtis-first $beta-codes) $bit) 1)
                 ⊤
                 ⊥)
             (curtis-g-outputs $bit (curtis-rest $beta-codes)))))

(= (curtis-g-tables $bit $k $beta-codes)
   (if (== $bit $k)
       Nil
       (Cons (curtis-g-outputs $bit $beta-codes)
             (curtis-g-tables (#+ $bit 1) $k $beta-codes))))

(= (curtis-zero-row $phi $m)
   (if (== $phi (pow-math 2 $m))
       Nil
       (Cons ⊥ (curtis-zero-row (#+ $phi 1) $m))))

(= (curtis-h-row $c $codes $classes $m)
   (let* (($idx (curtis-class-index $c $codes 0)))
     (if (== $idx -1)
         (curtis-zero-row 0 $m)
         (curtis-nth $idx $classes))))

(= (curtis-h-outputs $c $k $codes $classes $m)
   (if (== $c (pow-math 2 $k))
       Nil
       (curtis-append
          (curtis-h-row $c $codes $classes $m)
          (curtis-h-outputs (#+ $c 1) $k $codes $classes $m))))

;; Formula evaluation, used to validate bi-decomposition candidates.
(= (curtis-eval-literal $v $i $vars)
   (== (curtis-bit $i (curtis-var-index $v $vars 0)) 1))

(= (curtis-eval $f $i $vars)
   (if (== $f 𝔽)
       False
       (if (== $f 𝕋)
           True
           (if (is-expr $f)
               (case (car-atom $f)
                 ((∧ (and (curtis-eval (curtis-and-fst $f) $i $vars)
                          (curtis-eval (curtis-and-snd $f) $i $vars)))
                  (∨ (or (curtis-eval (curtis-or-fst $f) $i $vars)
                         (curtis-eval (curtis-or-snd $f) $i $vars)))
                  (¬ (not (curtis-eval (curtis-neg-arg $f) $i $vars)))
                  ($else False)))
               (curtis-eval-literal $f $i $vars)))))

(= (curtis-table-failures $formula $outputs $vars $i)
   (if (== $outputs Nil)
       0
       (#+ (if (== (curtis-eval $formula $i $vars)
                   (== (curtis-first $outputs) ⊤))
               0
               1)
           (curtis-table-failures $formula (curtis-rest $outputs)
                                  $vars (#+ $i 1)))))

(= (curtis-validated $vars $outputs $candidate)
   (if (== $candidate None)
       None
       (let* (($pair (curtis-some-value $candidate))
              ($formula (curtis-pair-snd $pair)))
         (if (== (curtis-table-failures $formula $outputs $vars 0) 0)
             $candidate
             None))))

;; Recursive factorization
;; -----------------------
;; A result is the pair (, cost formula).
(= (curtis-pair-fst (, $a $b)) $a)
(= (curtis-pair-snd (, $a $b)) $b)

(= (curtis-better $a $b)
   (if (< (curtis-pair-fst $a) (curtis-pair-fst $b)) $a $b))

(= (curtis-best-of $candidate $best)
   (if (== $candidate None)
       $best
       (curtis-better (curtis-some-value $candidate) $best)))

(= (curtis-factor-tables $allow-bi $vars Nil) Nil)
(= (curtis-factor-tables $allow-bi $vars (Cons $table $rest))
   (Cons (curtis-pair-snd (curtis-factor-mode $allow-bi $vars $table))
         (curtis-factor-tables $allow-bi $vars $rest)))

(= (curtis-code-map $vars $formulas)
   (if (== $vars Nil)
       Nil
       (Cons (, (curtis-first $vars) (curtis-first $formulas))
             (curtis-code-map (curtis-rest $vars) (curtis-rest $formulas)))))

;; Ashenhurst candidate: f(B,F) = H(G(B),F).
(= (curtis-decomp-candidate $allow-bi $vars $outputs $mask)
   (let* (($n (curtis-length $vars))
          ($b (curtis-popcount $mask))
          ($m (#- $n $b))
          ($B (curtis-mask-vars 1 $mask $vars 0))
          ($F (curtis-mask-vars 0 $mask $vars 0))
          ($cofactors (curtis-cofactors $mask $n $outputs 0 $b $m))
          ($classified (curtis-classify $cofactors Nil Nil))
          ($classes (curtis-pair-fst $classified))
          ($labels (curtis-pair-snd $classified))
          ($nu (curtis-length $classes))
          ($k (curtis-log2up $nu 1 0)))
     (if (>= $k $b)
         None
         (let* (($codes-list (curtis-select-codes
                               (curtis-range 0 (#- (pow-math 2 $k) 1))
                               $nu)))
           (if (== $codes-list Nil)
               None
               (Some (curtis-best-codes $allow-bi $vars $outputs $B $F $classes $labels
                                        $codes-list $k $m (, 1000000000 𝔽))))))))

(= (curtis-best-codes $allow-bi $vars $outputs $B $F $classes $labels $codes-list $k $m $best)
   (if (== $codes-list Nil)
       $best
       (let* (($codes (curtis-first $codes-list))
              ($beta-codes (curtis-beta-codes $labels $codes))
              ($g-tables (curtis-g-tables 0 $k $beta-codes))
              ($g-formulas (curtis-factor-tables $allow-bi $B $g-tables))
              ($h-vars (curtis-append (curtis-code-vars $k) $F))
              ($h-outputs (curtis-h-outputs 0 $k $codes $classes $m))
              ($h-formula (curtis-pair-snd
                            (curtis-factor-mode $allow-bi $h-vars $h-outputs)))
              ($subst (curtis-subst $h-formula
                                    (curtis-code-map (curtis-code-vars $k)
                                                     $g-formulas)))
              ($candidate (, (curtis-literal-count $subst) $subst))
              ($next (curtis-best-of
                       (curtis-validated $vars $outputs (Some $candidate))
                       $best)))
         (curtis-best-codes $allow-bi $vars $outputs $B $F $classes $labels
                            (curtis-rest $codes-list) $k $m $next))))

(= (curtis-mask-vars $want $mask $vars $i)
   (if (== $vars Nil)
       Nil
       (if (== (curtis-bit $mask $i) $want)
           (Cons (curtis-first $vars)
                 (curtis-mask-vars $want $mask (curtis-rest $vars) (#+ $i 1)))
           (curtis-mask-vars $want $mask (curtis-rest $vars) (#+ $i 1)))))

(= (curtis-proper-masks $i $last)
   (if (> $i $last)
       Nil
       (Cons $i (curtis-proper-masks (#+ $i 1) $last))))

(= (curtis-best-decompositions $allow-bi $vars $outputs $masks $best)
   (if (== $masks Nil)
       $best
       (let* (($candidate (curtis-decomp-candidate
                            $allow-bi $vars $outputs (curtis-first $masks))))
         (curtis-best-decompositions
            $allow-bi $vars $outputs
            (curtis-rest $masks)
            (curtis-best-of $candidate $best)))))

;; Bi-decomposition with a shared set
;; ----------------------------------
;; A ternary partition puts each variable in
;;   2 = shared S,  0 = only G,  1 = only H.
;; Then g is a function of S+G, h of S+H, and f = g op h for
;; op in {∨, ∧}.  This is the non-disjoint Curtis/bi-decomposition
;; step.  For a fixed shared assignment s, f_s must have a disjoint
;; bi-decomposition over the G-only and H-only variables.

(= (curtis-prepend-assign $x Nil) Nil)
(= (curtis-prepend-assign $x (Cons $a $as))
   (Cons (Cons $x $a) (curtis-prepend-assign $x $as)))

(= (curtis-ternary-lists $n)
   (if (== $n 0)
       (Cons Nil Nil)
       (curtis-append
          (curtis-prepend-assign 0 (curtis-ternary-lists (#- $n 1)))
          (curtis-append
             (curtis-prepend-assign 1 (curtis-ternary-lists (#- $n 1)))
             (curtis-prepend-assign 2 (curtis-ternary-lists (#- $n 1)))))))

(= (curtis-group-vars $code $assign $vars)
   (if (== $vars Nil)
       Nil
       (if (== (curtis-first $assign) $code)
           (Cons (curtis-first $vars)
                 (curtis-group-vars $code (curtis-rest $assign)
                                    (curtis-rest $vars)))
           (curtis-group-vars $code (curtis-rest $assign)
                              (curtis-rest $vars)))))

(= (curtis-matrix-index $s $x $y $slen $glen)
   (#+ $s (#+ (#* $x (pow-math 2 $slen))
              (#* $y (pow-math 2 (#+ $slen $glen))))))

(= (curtis-matrix-out $s $x $y $slen $glen $outs)
   (curtis-nth (curtis-matrix-index $s $x $y $slen $glen) $outs))

(= (curtis-all-y-true $s $x $slen $glen $hlen $outs $y)
   (if (== $y (pow-math 2 $hlen))
       True
       (if (== (curtis-matrix-out $s $x $y $slen $glen $outs) ⊤)
           (curtis-all-y-true $s $x $slen $glen $hlen $outs (#+ $y 1))
           False)))

(= (curtis-all-x-true $s $y $slen $glen $hlen $outs $x)
   (if (== $x (pow-math 2 $glen))
       True
       (if (== (curtis-matrix-out $s $x $y $slen $glen $outs) ⊤)
           (curtis-all-x-true $s $y $slen $glen $hlen $outs (#+ $x 1))
           False)))

(= (curtis-or-gs-row $s $slen $glen $hlen $outs $x)
   (if (== $x (pow-math 2 $glen))
       Nil
       (Cons (if (curtis-all-y-true $s $x $slen $glen $hlen $outs 0)
                 ⊤
                 ⊥)
             (curtis-or-gs-row $s $slen $glen $hlen $outs (#+ $x 1)))))

(= (curtis-or-hs-value $s $gs $slen $glen $hlen $outs $y $x $val)
   (if (== $x (pow-math 2 $glen))
       $val
       (if (== (curtis-nth $x $gs) ⊥)
           (let* (($f (curtis-matrix-out $s $x $y $slen $glen $outs)))
             (if (== $val dc)
                 (curtis-or-hs-value $s $gs $slen $glen $hlen $outs $y
                                     (#+ $x 1) $f)
                 (if (== $val $f)
                     (curtis-or-hs-value $s $gs $slen $glen $hlen $outs $y
                                         (#+ $x 1) $val)
                     None)))
           (curtis-or-hs-value $s $gs $slen $glen $hlen $outs $y
                               (#+ $x 1) $val))))

(= (curtis-or-hs-dc-row $s $gs $slen $glen $hlen $outs $y)
   (if (== $y (pow-math 2 $hlen))
       Nil
       (let* (($v (curtis-or-hs-value $s $gs $slen $glen $hlen $outs $y 0 dc)))
         (if (== $v None)
             None
             (let* (($rest (curtis-or-hs-dc-row $s $gs $slen $glen $hlen $outs
                                                (#+ $y 1))))
               (if (== $rest None)
                   None
                   (Cons $v $rest)))))))

(= (curtis-or-s-decomp $s $slen $glen $hlen $outs)
   (let* (($gs (curtis-or-gs-row $s $slen $glen $hlen $outs 0))
          ($hs (curtis-or-hs-dc-row $s $gs $slen $glen $hlen $outs 0)))
     (if (== $hs None)
         None
         (Some (, $gs $hs)))))

(= (curtis-or-rows $s $slen $glen $hlen $outs)
   (if (== $s (pow-math 2 $slen))
       (Some Nil)
       (let* (($row (curtis-or-s-decomp $s $slen $glen $hlen $outs)))
         (if (== $row None)
             None
             (let* (($rest (curtis-or-rows (#+ $s 1) $slen $glen $hlen $outs)))
               (if (== $rest None)
                   None
                   (Some (Cons (curtis-some-value $row)
                               (curtis-some-value $rest)))))))))

(= (curtis-rows-fsts Nil) Nil)
(= (curtis-rows-fsts (Cons (, $g $h) $rs))
   (curtis-append $g (curtis-rows-fsts $rs)))

(= (curtis-rows-snds Nil) Nil)
(= (curtis-rows-snds (Cons (, $g $h) $rs))
   (curtis-append $h (curtis-rows-snds $rs)))

(= (curtis-complement-outputs Nil) Nil)
(= (curtis-complement-outputs (Cons $o $os))
   (Cons (if (== $o ⊤) ⊥ ⊤) (curtis-complement-outputs $os)))

;; Fill dc entries of a truth table; returns all completions.
(= (curtis-prepend-each-value $v Nil) Nil)
(= (curtis-prepend-each-value $v (Cons $t $ts))
   (Cons (Cons $v $t) (curtis-prepend-each-value $v $ts)))

(= (curtis-fill-dc $table)
   (if (== $table Nil)
       (Cons Nil Nil)
       (let* (($v (curtis-first $table))
              ($tables (curtis-fill-dc (curtis-rest $table))))
         (if (== $v dc)
             (curtis-append
                (curtis-prepend-each-value ⊤ $tables)
                (curtis-prepend-each-value ⊥ $tables))
             (curtis-prepend-each-value $v $tables)))))

(= (curtis-best-dc-factor $mode $vars $table $best)
   (let* (($tables (curtis-fill-dc $table)))
     (curtis-best-dc-factor-list $mode $vars $tables $best)))

(= (curtis-best-dc-factor-list $mode $vars Nil $best) $best)
(= (curtis-best-dc-factor-list $mode $vars (Cons $table $rest) $best)
   (let* (($candidate (curtis-factor-mode $mode $vars $table)))
     (curtis-best-dc-factor-list $mode $vars $rest
                                 (curtis-better $candidate $best))))

(= (curtis-bi-or-candidate $n $sg $sh $slen $glen $hlen $perm)
   (let* (($rows (curtis-or-rows 0 $slen $glen $hlen $perm)))
     (if (== $rows None)
         None
         (let* (($rs (curtis-some-value $rows))
                ($gt (curtis-rows-fsts $rs))
                ($ht (curtis-rows-snds $rs))
                ($mg (if (< (curtis-length $sg) $n) True False))
                ($mh (if (< (curtis-length $sh) $n) True False))
                ($gf (curtis-pair-snd (curtis-factor-mode $mg $sg $gt)))
                ($hf (curtis-pair-snd
                        (curtis-best-dc-factor $mh $sh $ht (, 1000000000 𝔽))))
                ($f (∨ $gf $hf)))
           (Some (, (curtis-literal-count $f) $f))))))

(= (curtis-bi-and-candidate $n $sg $sh $slen $glen $hlen $perm)
   (let* (($rows (curtis-or-rows 0 $slen $glen $hlen
                                 (curtis-complement-outputs $perm))))
     (if (== $rows None)
         None
         (let* (($rs (curtis-some-value $rows))
                ($gt (curtis-rows-fsts $rs))
                ($ht (curtis-rows-snds $rs))
                ($mg (if (< (curtis-length $sg) $n) True False))
                ($mh (if (< (curtis-length $sh) $n) True False))
                ($gf (curtis-pair-snd (curtis-factor-mode $mg $sg $gt)))
                ($hf (curtis-pair-snd
                        (curtis-best-dc-factor $mh $sh $ht (, 1000000000 𝔽))))
                ($f (∧ (¬ $gf) (¬ $hf))))
           (Some (, (curtis-literal-count $f) $f))))))

(= (curtis-bi-partition $vars $outputs $assign)
   (let* (($n (curtis-length $vars))
          ($S (curtis-group-vars 2 $assign $vars))
          ($G (curtis-group-vars 0 $assign $vars))
          ($H (curtis-group-vars 1 $assign $vars))
          ;; The row tables are accumulated s-major, so the factor
          ;; variable order is G+S (G bits low) and H+S (H bits low).
          ($sg (curtis-append $G $S))
          ($sh (curtis-append $H $S))
          ($order (curtis-append $S (curtis-append $G $H)))
          ($perm (curtis-permute-outputs $vars $order $outputs 0))
          ($slen (curtis-length $S))
          ($glen (curtis-length $G))
          ($hlen (curtis-length $H)))
     (if (and (== $G Nil) (== $H Nil))
         None
         (if (and (== (curtis-length $sg) $n)
                  (== (curtis-length $sh) $n))
             None
             (let* (($b0 (, 1000000000 𝔽))
                    ($b1 (curtis-best-of
                             (curtis-validated $vars $outputs
                               (curtis-bi-or-candidate $n $sg $sh
                                                       $slen $glen $hlen $perm))
                             $b0))
                    ($b2 (curtis-best-of
                             (curtis-validated $vars $outputs
                               (curtis-bi-and-candidate $n $sg $sh
                                                        $slen $glen $hlen $perm))
                             $b1)))
               (Some $b2))))))

(= (curtis-best-bi $vars $outputs $assignments $best)
   (if (== $assignments Nil)
       $best
       (curtis-best-bi
          $vars $outputs
          (curtis-rest $assignments)
          (curtis-best-of (curtis-bi-partition $vars $outputs
                                               (curtis-first $assignments))
                          $best))))

(= (curtis-unary-factor $vars $outputs)
   (let* (($x (curtis-first $vars))
          ($a (curtis-first $outputs))
          ($b (curtis-nth 1 $outputs)))
     (if (== $a $b)
         (if (== $a ⊤) (, 0 𝕋) (, 0 𝔽))
         (if (== $a ⊤)
             (, 1 (¬ $x))
             (, 1 $x)))))

;; Lower bound: every essential variable must occur at least once.
(= (curtis-essential-bit? $p $n $outputs $i)
   (if (>= $i (pow-math 2 $n))
       False
       (if (== (curtis-bit $i $p) 1)
           (curtis-essential-bit? $p $n $outputs (#+ $i 1))
           (if (== (curtis-nth $i $outputs)
                  (curtis-nth (#+ $i (pow-math 2 $p)) $outputs))
               (curtis-essential-bit? $p $n $outputs (#+ $i 1))
               True))))

(= (curtis-essential-count $p $n $outputs $c)
   (if (== $p $n)
       $c
       (curtis-essential-count
          (#+ $p 1) $n $outputs
          (if (curtis-essential-bit? $p $n $outputs 0)
              (#+ $c 1)
              $c))))

(= (curtis-factor-mode $allow-bi $vars $outputs)
   (let* (($constant (curtis-constant-formula $outputs)))
     (if (not (== $constant None))
         (, 0 $constant)
         (if (== $vars Nil)
             (, 0 (if (== (curtis-first $outputs) ⊤) 𝕋 𝔽))
             (if (== (curtis-length $vars) 1)
                 (curtis-unary-factor $vars $outputs)
                 (let* (($n (curtis-length $vars))
                        ($dnf (, (curtis-literal-count
                                  (curtis-direct-formula $vars $outputs))
                                 (curtis-direct-formula $vars $outputs)))
                        ($direct (curtis-better
                                    $dnf
                                    (curtis-bcf-candidate $vars $outputs)))
                        ($lb (curtis-essential-count
                                0 $n $outputs 0)))
                   (if (== (curtis-pair-fst $direct) $lb)
                       $direct
                       (let* (($masks (curtis-proper-masks
                                         1 (#- (pow-math 2 $n) 2)))
                              ($best (curtis-best-decompositions
                                        $allow-bi $vars $outputs $masks
                                        $direct)))
                         (if $allow-bi
                             (curtis-best-bi $vars $outputs
                                             (curtis-ternary-lists $n)
                                             $best)
                             $best)))))))))

(= (curtis-factor $vars $outputs)
   (curtis-factor-mode True $vars $outputs))

(= (curtis-factor-disjoint $vars $outputs)
   (curtis-factor-mode False $vars $outputs))

;; Public entries.
(= (curtis-minimal $vars (, $indices $outputs))
   (curtis-factor $vars $outputs))

(= (curtis $vars (, $indices $outputs))
   (curtis-pair-snd (curtis-factor $vars $outputs)))
