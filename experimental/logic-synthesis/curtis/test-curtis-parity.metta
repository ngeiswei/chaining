;; Parity test for curtis.metta
;;
;; N=3 keeps the exhaustive bi-decomposition search small.  The formula
;; is checked against the complete parity table.

!(import! &self ./curtis.metta)
!(import! &self ../shannon/benchmarks.metta)

(= (N) 3)
(= (vars) (variableList 1 (N)))
(= (outputs) (parityOutputList 0 (N)))
(= (tbl) (, (inputList 0 (N)) (outputs)))
(= (result) (curtis-minimal (vars) (tbl)))

!(test (curtis-table-failures (curtis-pair-snd (result))
                              (outputs) (vars) 0)
       0)

!(println! (Cons PARITY (Cons (N) (Cons (result) Nil))))
