;; Disjunction test for anf-mobius.metta
;;
;; The goal of this test is to have anf-mobius *compute* an expression
;; for the disjunction of the N input features f1, ..., fN.  Disjunction
;; here means: True when at least one of the Fi's is True, False when
;; they are all False.  The features are encoded in the natural way,
;; fi(x) = (bit (i-1) of x), over the domain x ∈ {0, ..., 2^N - 1}.
;;
;; Its ANF is the exclusive disjunction of the conjunction of *every*
;; non-empty subset of the features, so the answer holds 2^N - 1 cubes
;; (against N for parity): it is the answer, not the search, that grows
;; here.
;;
;; This is the counterpoint of [test-anf-map-disjunction.metta]: same
;; problem, but solved by the Möbius transform of the complete truth
;; table rather than by a backward chainer searching for a proof.  So
;; there is no budget, no tabling and no candidate space here, only the
;; arity N: one recursive call over the 2^N points of the table, in
;; Θ(N·2^N).
;;
;; Load the code under test
!(import! &self ./anf-mobius.metta)

;;;;;;;;;;;;;;;;;;;;;;
;; Hyper-parameters ;;
;;;;;;;;;;;;;;;;;;;;;;

;; Number of input features (i.e. bits).  Features are named f1, f2,
;; ..., fN, and the domain is {0, 1, ..., 2^N - 1}.
;;
;; The names must be in increasing @< order for the answer to be a
;; canonical ANF, which they are as long as N <= 9 (f10 sorts before
;; f2).
(= (N) 8)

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
;; anf-mobius expects.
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
   (≗ map (inputList 0 $n) (disjunctionOutputList 0 $n)))

;;;;;;;;;;;;;;
;; Run test ;;
;;;;;;;;;;;;;;

;; Transform the truth table, check that the answer is a canonical ANF,
;; and print it.
!(anf-mobius (variableList 1 (N)) (buildDisjunctionTable (N)))
