;; shannon-exp: one Shannon recursion, two normal forms
;; ================================================
;;
;; The generic divide-and-conquer algorithm lives in shannon.metta.  This
;; entry point loads the two specializations:
;;
;;   anf-instance.metta   deferred Möbius transform for ANF
;;   bcf-instance.metta   Brown's recursive multiplication for BCF
;;
;; The functions they publish are
;;
;;   anf-shannon variables table   -- ANF via the generic recursion
;;   bcf-shannon variables table   -- BCF via the generic recursion
;;
;; where a table has the usual shape (,(indices) (outputs)).  The direct
;; implementations remain available as anf-mobius.metta and bcf.metta for
;; comparison.
;;
;; The combine argument of shannon is a function of three arguments:
;; the split variable and the two recursive results.  one and zero are
;; the constants for the constant-true and constant-false leaves.

!(import! &self ./shannon.metta)
!(import! &self ./anf-instance.metta)
!(import! &self ./bcf-instance.metta)
