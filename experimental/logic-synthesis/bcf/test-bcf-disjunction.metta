;; Disjunction test for bcf.metta
;;
;; The goal of this test is to have bcf *compute* an expression for the
;; disjunction of the N input features f1, ..., fN.  Disjunction here
;; means: True when at least one of the Fi's is True, False when they
;; are all False.  The features are encoded in the natural way,
;; fi(x) = (bit (i-1) of x), over the domain x ∈ {0, ..., 2^N - 1}.
;;
;; Its Blake canonical form is the disjunction of the N features
;; themselves: each fi is a prime implicant, and no larger cube is one.
;; Unlike the ANF, which holds 2^N - 1 cubes, the BCF holds only N
;; cubes, so this is a case where the BCF is much smaller than the ANF.
;;
;; This is the counterpart of [test-anf-mobius-disjunction.metta]: same
;; problem, solved by the recursive Blake canonical form instead of the
;; Möbius transform.  There is no budget and no candidate space here,
;; only the arity N.
;;
;; Load the code under test
!(import! &self ./bcf.metta)

;;;;;;;;;;;;;;;;;;;;;;
;; Hyper-parameters ;;
;;;;;;;;;;;;;;;;;;;;;;

;; Number of input features (i.e. bits).  Features are named f1, f2,
;; ..., fN, and the domain is {0, 1, ..., 2^N - 1}.
;;
;; It takes about 10 seconds for N = 16.
(= (N) 16)

;;;;;;;;;;;;;
;; Helpers ;;
;;;;;;;;;;;;;

;; getBit x i: i-th bit of integer x (returns 0 or 1, 0-indexed).
(= (getBit $x $i)
   (if (== $i 0)
       (#mod $x 2)
       (getBit (#div $x 2) (#- $i 1))))

;; disjunctionBit x n: disjunction of bits 0..n-1 of x.  Returns ⊤ if
;; at least one of them is set, ⊥ otherwise.
(= (disjunctionBit $x $n)
   (if (== $n 0)
       ⊥
       (if (== (getBit $x (#- $n 1)) 1)
           ⊤
           (disjunctionBit $x (#- $n 1)))))

;; atomicPredName i: "f1", "f2", ..., the name of the i-th input feature.
(= (atomicPredName $i) (atom_concat "f" $i))

;; variableList i n: the variables f_i, ..., f_n as a list, that is in
;; increasing order of the bit each of them stands for, which is what
;; bcf expects.
(= (variableList $i $n)
   (if (> $i $n)
       Nil
       (Cons (atomicPredName $i) (variableList (#+ $i 1) $n))))

;; inputList x n: the map inputs, i.e. (Cons x (Cons x+1 ... Nil)) for
;; all domain points x, ..., 2^n - 1.
(= (inputList $x $n)
   (if (== $x (pow-math 2 $n))
       Nil
       (Cons $x (inputList (#+ $x 1) $n))))

;; disjunctionOutputList x n: the disjunction for all domain points
;; x, ..., 2^n - 1.
(= (disjunctionOutputList $x $n)
   (if (== $x (pow-math 2 $n))
       Nil
       (Cons (disjunctionBit $x $n)
             (disjunctionOutputList (#+ $x 1) $n))))

;;;;;;;;;;;;;;;;;;;;
;; Query building ;;
;;;;;;;;;;;;;;;;;;;;

;; The complete truth table to transform.
(= (buildDisjunctionTable $n)
   (, (inputList 0 $n) (disjunctionOutputList 0 $n)))

;;;;;;;;;;;;;;
;; Run test ;;
;;;;;;;;;;;;;;

;; Transform the truth table and print the BCF.
!(println! (bcf (variableList 1 (N)) (buildDisjunctionTable (N))))
