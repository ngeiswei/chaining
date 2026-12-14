;; Parity test for bcf.metta
;;
;; The goal of this test is to have bcf *compute* an expression for the
;; parity bit of the N input features f1, ..., fN.  Parity here means:
;; True when an even number of Fi's are True, False when an odd number
;; are.  The features are encoded in the natural way,
;; fi(x) = (bit (i-1) of x), over the domain x ∈ {0, ..., 2^N - 1}.
;;
;; Every ON minterm of the parity function is a prime implicant, because
;; changing any one of its literals moves to an OFF minterm.  Its Blake
;; canonical form is therefore the disjunction of all 2^(N-1) ON
;; minterms: unlike the ANF, which holds N+1 cubes, the BCF is
;; exponential here.  The default N is consequently smaller than in
;; [test-anf-mobius-parity.metta]; raise it to see the BCF blow up.
;;
;; This is the counterpart of [test-anf-mobius-parity.metta]: same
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
;; It takes about 4 seconds for N = 9.
(= (N) 9)

;;;;;;;;;;;;;
;; Helpers ;;
;;;;;;;;;;;;;

;; getBit x i: i-th bit of integer x (returns 0 or 1, 0-indexed).
(= (getBit $x $i)
   (if (== $i 0)
       (#mod $x 2)
       (getBit (#div $x 2) (#- $i 1))))

;; parityBit x n: parity of bits 0..n-1 of x.  Returns ⊤ if the count
;; of set bits is even, ⊥ otherwise.
(= (parityBit $x $n)
   (if (== $n 0)
       ⊤
       (let* (($bit (== (getBit $x (#- $n 1)) 1))
              ($rest (parityBit $x (#- $n 1))))
         (if $bit
             (if (== $rest ⊥) ⊤ ⊥)
             $rest))))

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

;; parityOutputList x n: the parity bit for all domain points
;; x, ..., 2^n - 1.
(= (parityOutputList $x $n)
   (if (== $x (pow-math 2 $n))
       Nil
       (Cons (parityBit $x $n)
             (parityOutputList (#+ $x 1) $n))))

;;;;;;;;;;;;;;;;;;;;
;; Query building ;;
;;;;;;;;;;;;;;;;;;;;

;; The complete truth table to transform.
(= (buildParityTable $n)
   (, (inputList 0 $n) (parityOutputList 0 $n)))

;;;;;;;;;;;;;;
;; Run test ;;
;;;;;;;;;;;;;;

;; Transform the truth table and print the BCF.
!(println! (bcf (variableList 1 (N)) (buildParityTable (N))))
