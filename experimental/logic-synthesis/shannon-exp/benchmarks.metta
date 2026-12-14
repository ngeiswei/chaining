;; Shared truth-table builders for the shannon-exp benchmarks
;; ======================================================
;;
;; These are the same problem encodings as the anf and bcf benchmark
;; files, collected here once so that each problem file only sets its
;; (N) and prints the two specializations.
;;
;; Domain points are integers x in {0, ..., 2^n - 1}; bit j of x is the
;; truth value of the j-th variable, the first variable being the least
;; significant bit.

;; getBit x i: i-th bit of integer x (0-indexed).
(= (getBit $x $i)
   (if (== $i 0)
       (#mod $x 2)
       (getBit (#div $x 2) (#- $i 1))))

;; atomicPredName i: f1, f2, ...
(= (atomicPredName $i) (atom_concat "f" $i))

;; variableList i n: f_i, ..., f_n.
(= (variableList $i $n)
   (if (> $i $n)
       Nil
       (Cons (atomicPredName $i) (variableList (#+ $i 1) $n))))

;; inputList x n: x, x+1, ..., 2^n - 1.
(= (inputList $x $n)
   (if (== $x (pow-math 2 $n))
       Nil
       (Cons $x (inputList (#+ $x 1) $n))))

;; Boolean features of a domain point.
(= (disjunctionBit $x $n)
   (if (== $n 0)
       ⊥
       (if (== (getBit $x (#- $n 1)) 1)
           ⊤
           (disjunctionBit $x (#- $n 1)))))

(= (parityBit $x $n)
   (if (== $n 0)
       ⊤
       (let* (($bit (== (getBit $x (#- $n 1)) 1))
              ($rest (parityBit $x (#- $n 1))))
         (if $bit
             (if (== $rest ⊥) ⊤ ⊥)
             $rest))))

(= (trueInputCount $x $n)
   (if (== $n 0)
       0
       (+ (getBit $x (#- $n 1))
          (trueInputCount $x (#- $n 1)))))

(= (majorityBit $x $n)
   (if (> (* 2 (trueInputCount $x $n)) $n) ⊤ ⊥))

;; Output columns.
(= (disjunctionOutputList $x $n)
   (if (== $x (pow-math 2 $n))
       Nil
       (Cons (disjunctionBit $x $n)
             (disjunctionOutputList (#+ $x 1) $n))))

(= (parityOutputList $x $n)
   (if (== $x (pow-math 2 $n))
       Nil
       (Cons (parityBit $x $n)
             (parityOutputList (#+ $x 1) $n))))

(= (majorityOutputList $x $n)
   (if (== $x (pow-math 2 $n))
       Nil
       (Cons (majorityBit $x $n)
             (majorityOutputList (#+ $x 1) $n))))

;; Complete tables.
(= (buildDisjunctionTable $n)
   (, (inputList 0 $n) (disjunctionOutputList 0 $n)))

(= (buildParityTable $n)
   (, (inputList 0 $n) (parityOutputList 0 $n)))

(= (buildMajorityTable $n)
   (, (inputList 0 $n) (majorityOutputList 0 $n)))

;; Multiplexer
;; -----------
;;
;; N address bits a1, ..., aN and 2^N data wires d0, ..., d(2^N-1).
;; The output is the addressed data wire.  The names a1 ... d7 stay in
;; increasing @< order for N <= 3, which keeps the printed formulas
;; readable; for larger N, zero-pad the data names as d00, ..., d15.

(= (addressValue $x $i $n)
   (if (== $i $n)
       0
       (+ (* (getBit $x $i) (pow-math 2 $i))
          (addressValue $x (#+ $i 1) $n))))

(= (multiplexBit $x $n)
   (if (== (getBit $x (#+ $n (addressValue $x 0 $n))) 1)
       ⊤
       ⊥))

(= (variableName $i $n)
   (if (<= $i $n)
       (atom_concat "a" $i)
       (atom_concat "d" (#- $i (#+ $n 1)))))

(= (variableListMux $i $m $n)
   (if (> $i $m)
       Nil
       (Cons (variableName $i $n)
             (variableListMux (#+ $i 1) $m $n))))

(= (multiplexInputs $n) (+ $n (pow-math 2 $n)))

(= (multiplexOutputList $x $n $m)
   (if (== $x (pow-math 2 $m))
       Nil
       (Cons (multiplexBit $x $n)
             (multiplexOutputList (#+ $x 1) $n $m))))

(= (buildMultiplexTable $n $m)
   (, (inputList 0 $m) (multiplexOutputList 0 $n $m)))
