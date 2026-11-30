;; Multiplex test for anf-mobius.metta
;;
;; The goal of this test is to have anf-mobius *compute* an expression
;; for a 2^N-to-1 multiplexer.  A multiplexer has an N-bit binary
;; address and 2^N data wires, and its output is the value of the single
;; wire that the address selects.  So the output is True when exactly
;; the addressed wire is True, and False when it is False -- whatever
;; the other wires say.
;;
;; Note that here N is *not* the number of inputs: the number of inputs
;; is M = N + 2^N, the N address bits plus the 2^N data wires.  The
;; inputs are encoded as the bits of the domain point x ∈ {0, ...,
;; 2^M - 1}, in the natural way:
;;
;;   - f1, ..., fN are the address bits, fi(x) = (bit (i-1) of x), i.e.
;;     the address of x is (bit (N-1) ... bit 0) of x;
;;
;;   - f(N+1), ..., f(N+2^N) are the data wires, wire j (0-indexed) is
;;     f(N+j+1) = (bit (N+j) of x);
;;
;; and the target is the value of the wire named by the address, i.e.
;; the bit (N + address(x)) of x.
;;
;; This is the counterpoint of [test-anf-map-multiplex.metta]: same
;; problem, but solved by the Möbius transform of the complete truth
;; table rather than by a backward chainer searching for a proof.  So
;; there is no budget, no tabling and no candidate space here, only N:
;; one recursive call over the 2^M points of the table, in Θ(M·2^M).
;;
;; Load the code under test
!(import! &self ./anf-mobius.metta)

;;;;;;;;;;;;;;;;;;;;;;
;; Hyper-parameters ;;
;;;;;;;;;;;;;;;;;;;;;;

;; Width of the address (i.e. number of address bits).  The number of
;; inputs, and therefore the number of bits of a domain point, is
;; (M) = N + 2^N.
;;
;; The names f1, ..., fM must be in increasing @< order for the answer
;; to be a canonical ANF, which they are as long as M <= 9 (f10 sorts
;; before f2).  Since M grows as 2^N, this already rules out N >= 3:
;; N=2 gives M=6, and N=3 would give M=11.  Going further means wider
;; names, e.g. f01 ... f11.
(= (N) 3)

;; Number of inputs of the multiplexer, and number of bits of a domain
;; point.
(= (M) (+ (N) (pow-math 2 (N))))

;;;;;;;;;;;;;
;; Helpers ;;
;;;;;;;;;;;;;

;; getBit x i: i-th bit of integer x (returns 0 or 1, 0-indexed).
(= (getBit $x $i)
   (if (== $i 0)
       (#mod $x 2)
       (getBit (#div $x 2) (#- $i 1))))

;; addressValue x i n: the value of the n-bit address held in bits
;; 0..n-1 of x, accumulated over bits i..n-1.
(= (addressValue $x $i $n)
   (if (== $i $n)
       0
       (+ (* (getBit $x $i) (pow-math 2 $i))
          (addressValue $x (#+ $i 1) $n))))

;; multiplexBit x n: the multiplexer output for the domain point x with
;; an n-bit address.  The data bits start at bit n, so the addressed
;; wire is bit (n + address of x).
(= (multiplexBit $x $n)
   (if (== (getBit $x (#+ $n (addressValue $x 0 $n))) 1)
       ⊤
       ⊥))

;; atomicPredName i: "f1", "f2", ..., the name of the i-th input feature.
(= (atomicPredName $i) (atom_concat "f" $i))

;; variableList i n: the variables f_i, ..., f_n as a list, that is in
;; increasing order of the bit each of them stands for, which is what
;; anf-mobius expects.
(= (variableList $i $n)
   (if (> $i $n)
       Nil
       (Cons (atomicPredName $i) (variableList (#+ $i 1) $n))))

;; inputList x m: the map inputs, i.e. (Cons x (Cons x+1 ... Nil)) for
;; all domain points x, ..., 2^m - 1.
(= (inputList $x $m)
   (if (== $x (pow-math 2 $m))
       Nil
       (Cons $x (inputList (#+ $x 1) $m))))

;; multiplexOutputList x n m: the multiplexer output for all domain
;; points x, ..., 2^m - 1, for an n-bit address.
(= (multiplexOutputList $x $n $m)
   (if (== $x (pow-math 2 $m))
       Nil
       (Cons (multiplexBit $x $n)
             (multiplexOutputList (#+ $x 1) $n $m))))

;;;;;;;;;;;;;;;;;;;;
;; Query building ;;
;;;;;;;;;;;;;;;;;;;;

;; The complete truth table to transform.
(= (buildMultiplexTable $n $m)
   (≗ map (inputList 0 $m) (multiplexOutputList 0 $n $m)))

;;;;;;;;;;;;;;
;; Run test ;;
;;;;;;;;;;;;;;

;; Transform the truth table, check that the answer is a canonical ANF,
;; and print it.
!(anf-mobius (variableList 1 (M)) (buildMultiplexTable (N) (M)))
