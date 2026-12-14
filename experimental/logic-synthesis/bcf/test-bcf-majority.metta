;; Majority test for bcf.metta
;;
;; The goal of this test is to have bcf *compute* an expression for the
;; majority of the N input features f1, ..., fN.  Majority here means:
;; True when strictly more than half of the Fi's are True, False
;; otherwise.  The features are encoded in the natural way,
;; fi(x) = (bit (i-1) of x), over the domain x ∈ {0, ..., 2^N - 1}.
;;
;; The Blake canonical form holds all prime implicants, including the
;; consensus terms that a minimal sum of products would delete.  It is
;; therefore larger than a minimal DNF, and larger than the ANF of the
;; same function in general.
;;
;; This is the counterpart of [test-anf-mobius-majority.metta]: same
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
;; It takes about 12 seconds for N = 10.
(= (N) 10)

;;;;;;;;;;;;;
;; Helpers ;;
;;;;;;;;;;;;;

;; getBit x i: i-th bit of integer x (returns 0 or 1, 0-indexed).
(= (getBit $x $i)
   (if (== $i 0)
       (#mod $x 2)
       (getBit (#div $x 2) (#- $i 1))))

;; trueInputCount x n: number of bits 0..n-1 of x that are set, that is
;; the number of the N inputs fi(x) that are True.
(= (trueInputCount $x $n)
   (if (== $n 0)
       0
       (+ (getBit $x (#- $n 1))
          (trueInputCount $x (#- $n 1)))))

;; majorityBit x n: majority of bits 0..n-1 of x.  Returns ⊤ when
;; strictly more than half of them are set, ⊥ otherwise.
(= (majorityBit $x $n)
   (if (> (* 2 (trueInputCount $x $n)) $n) ⊤ ⊥))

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

;; majorityOutputList x n: the majority for all domain points
;; x, ..., 2^n - 1.
(= (majorityOutputList $x $n)
   (if (== $x (pow-math 2 $n))
       Nil
       (Cons (majorityBit $x $n)
             (majorityOutputList (#+ $x 1) $n))))

;;;;;;;;;;;;;;;;;;;;
;; Query building ;;
;;;;;;;;;;;;;;;;;;;;

;; The complete truth table to transform.
(= (buildMajorityTable $n)
   (, (inputList 0 $n) (majorityOutputList 0 $n)))

;;;;;;;;;;;;;;
;; Run test ;;
;;;;;;;;;;;;;;

;; Transform the truth table and print the BCF.
!(println! (bcf (variableList 1 (N)) (buildMajorityTable (N))))
