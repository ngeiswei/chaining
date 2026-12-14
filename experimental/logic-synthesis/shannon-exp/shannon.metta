;; Generic Shannon recursion
;; =========================
;;
;; Both the Möbius transform for ANF and Brown's recursive multiplication
;; for BCF have the same control structure: split a complete truth table
;; along the least significant variable into its two cofactors, transform
;; each cofactor recursively, and combine the two results with a rule
;; supplied by the normal form.
;;
;; This file contains only that control structure.  It knows nothing about
;; ANF or BCF: the algebra is passed in.
;;
;;   shannon variables outputs combine one zero
;;
;; where
;;
;;   variables  the variables, first variable = least significant bit
;;   outputs    the truth table in minterm order (2^n entries)
;;   combine    (combine x f0 f1): build the formula for f from the
;;              variable x and the formulas of the two cofactors
;;   one        the formula for the constant true
;;   zero       the formula for the constant false
;;
;; The base case is a single output with no variable left: the constant
;; true or false, represented by one or zero.  A single output with
;; variables left describes an incomplete truth table, which this
;; recursion deliberately does not support.
;;
;; For a complete table the result is
;;
;;   T(f) = combine(x, T(f[x := 0]), T(f[x := 1]))
;;
;; and each algorithm supplies its own combine:
;;
;;   ANF:  combine(x, A0, A1) = A0 ⊻ x·(A0 ⊻ A1)
;;   BCF:  combine(x, P0, P1) = ABS(P0 × P1)
;;                              ⊎ x·ABSREL(P1, P0)
;;                              ⊎ ¬x·ABSREL(P0, P1)
;;
;; The ANF combine is linear over GF(2); the BCF combine is the nonlinear
;; absorption/consensus combination of Brown's equations (3.15)-(3.18).

;; Entries at even positions: the cofactor x = 0.  The list is assumed to
;; have an even number of entries.
(= (shannon-evens Nil) Nil)
(= (shannon-evens (Cons $x (Cons $y $rest)))
   (Cons $x (shannon-evens $rest)))

;; Entries at odd positions: the cofactor x = 1.  The list is assumed to
;; have an even number of entries.
(= (shannon-odds Nil) Nil)
(= (shannon-odds (Cons $x (Cons $y $rest)))
   (Cons $y (shannon-odds $rest)))

;; The generic recursion.
;;
;; The combine argument is applied as a function: in MeTTa a variable can
;; stand in the head position, so ($combine $v $f0 $f1) invokes the
;; combine rule passed by the instantiation.

(= (shannon Nil (Cons $o Nil) $combine $one $zero)
   (if (== $o ⊤)
       $one
       $zero))

(= (shannon (Cons $v $vs) (Cons $o₀ (Cons $o₁ $os)) $combine $one $zero)
   (let* (($f₀ (shannon $vs (Cons $o₀ (shannon-evens $os))
                       $combine $one $zero))
          ($f₁ (shannon $vs (Cons $o₁ (shannon-odds $os))
                       $combine $one $zero)))
     ($combine $v $f₀ $f₁)))
