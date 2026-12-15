;; BCF specialization of the generic Shannon recursion
;; ===================================================
;;
;; Brown's recursive multiplication computes the Blake canonical form.
;; With P0 = BCF(f0) and P1 = BCF(f1), its Shannon step is
;;
;;   H  = P0 × P1
;;   G0 = x·ABSREL(P1, P0)
;;   G1 = ¬x·ABSREL(P0, P1)
;;   BCF(f) = ABS(H) ⊎ G0 ⊎ G1
;;
;; This is Brown's equations (3.15)-(3.18).  Unlike the ANF combine, this
;; is nonlinear: it multiplies the two results, adds the x-free primes,
;; removes G terms already covered by those primes, and absorbs.  There is
;; no input-side table transform that would commute with it, which is why
;; the BCF combine is applied only after both recursive calls.
;;
;; The BCF formula operations (bcf-abs, bcf-products, bcf-prefix,
;; bcf-absrel, bcf-merge, ...) come from the sibling bcf package.  The BCF
;; module has no external imports of its own, so it loads cleanly from
;; this folder.

!(import! &self ./shannon.metta)
!(import! &self ../bcf/bcf.metta)

;; The Brown combine for one split variable.
(= (bcf-combine $v $f₀ $f₁)
   (let* (;; x-free prime implicants: BCF(f0 · f1)
          ($h (bcf-abs (bcf-products $f₀ $f₁)))
          ;; primes containing the split variable
          ($g₀ (bcf-prefix $v (bcf-absrel $f₁ $f₀)))
          ($g₁ (bcf-prefix (¬ $v) (bcf-absrel $f₀ $f₁))))
     ;; G terms already covered by an x-free prime are removed by the
     ;; absrel calls; the final abs makes the result canonical.
     (bcf-abs (bcf-merge $h (bcf-merge $g₀ $g₁)))))

;; Public BCF instantiation of the generic Shannon recursion.
(= (bcf-shannon $vars (, $indices $outputs))
   (shannon $vars $outputs bcf-combine 𝕋 𝔽))
