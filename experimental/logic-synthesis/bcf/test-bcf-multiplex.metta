;; Multiplex test for bcf.metta
;;
;; The goal of this test is to have bcf *compute* an expression for a
;; 2^N-to-1 multiplexer.  A multiplexer has an N-bit binary address and
;; 2^N data wires, and its output is the value of the single wire that
;; the address selects.  So the output is True when exactly the
;; addressed wire is True, and False when it is False -- whatever the
;; other wires say.
;;
;; Here N is *not* the number of inputs: the number of inputs is
;; M = N + 2^N, the N address bits plus the 2^N data wires.  The inputs
;; are encoded as the bits of the domain point x ∈ {0, ..., 2^M - 1}:
;;
;;   - a1, ..., aN are the address bits, ai(x) = (bit (i-1) of x), so
;;     the address of x is (bit (N-1) ... bit 0) of x;
;;
;;   - d0, ..., d(2^N-1) are the data wires, wire j being
;;     d_j(x) = (bit (N+j) of x);
;;
;; and the target is the value of the wire named by the address, that
;; is bit (N + address(x)) of x.
;;
;; The variable names differ from [test-anf-mobius-multiplex.metta]:
;; with M = N + 2^N, the names f1, ..., fM would stop being in
;; increasing @< order as soon as M >= 10 (f10 sorts before f2), which
;; bcf requires.  The names a1, ..., aN, d0, ..., d(2^N-1) stay in
;; increasing @< order for N <= 3, where the largest data index is 7.
;; Going further would need wider names, e.g. d00, ..., d15.
;;
;; A minimal sum of products has 2^N terms, one per data wire: the
;; address minterm that selects the wire, conjoined with the wire's
;; literal.  The Blake canonical form is larger.  Whenever a cube of
;; address assignments selects several data wires that are all True, the
;; address literals of that cube together with those data literals form
;; another prime implicant.  For N = 3 this gives 27 primes instead of
;; 8: for instance a1 a2 d3 d7 covers addresses 3 and 7, whose selected
;; wires are d3 and d7, so the output is True whether a3 is 0 or 1.
;;
;; This is the counterpart of [test-anf-mobius-multiplex.metta]: same
;; problem, solved by the recursive Blake canonical form instead of the
;; Möbius transform.  There is no budget and no candidate space here,
;; only N.
;;
;; Load the code under test
!(import! &self ./bcf.metta)

;;;;;;;;;;;;;;;;;;;;;;
;; Hyper-parameters ;;
;;;;;;;;;;;;;;;;;;;;;;

;; Width of the address (i.e. number of address bits).  The number of
;; inputs, and therefore the number of bits of a domain point, is
;; (M) = N + 2^N.
;;
;; It takes about 300ms for N = 3, almost 2 minutes for N = 4.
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

;; variableName i n: the name of the i-th input, 1-indexed.  Inputs
;; 1..n are the address bits a1, ..., an; the following ones are the
;; data wires d0, ..., d(2^n-1).
(= (variableName $i $n)
   (if (<= $i $n)
       (atom_concat "a" $i)
       (atom_concat "d" (#- $i (#+ $n 1)))))

;; variableList i m n: the variables of inputs i, ..., m, in increasing
;; order of the bit each of them stands for, which is what bcf expects.
(= (variableList $i $m $n)
   (if (> $i $m)
       Nil
       (Cons (variableName $i $n) (variableList (#+ $i 1) $m $n))))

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
   (, (inputList 0 $m) (multiplexOutputList 0 $n $m)))

;;;;;;;;;;;;;;
;; Run test ;;
;;;;;;;;;;;;;;

;; Transform the truth table and print the BCF.
!(println! (bcf (variableList 1 (M) (N)) (buildMultiplexTable (N) (M))))
