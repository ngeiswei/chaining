;; Disjunction test for curtis.metta
;;
;; N features f1, ..., fN.  The minimal factored form is the disjunction
;; of the N literals, with N literals.

!(import! &self ./curtis.metta)
!(import! &self ../shannon/benchmarks.metta)

(= (N) 4)
(= (vars) (variableList 1 (N)))
(= (outputs) (disjunctionOutputList 0 (N)))
(= (tbl) (, (inputList 0 (N)) (outputs)))
(= (result) (curtis-minimal (vars) (tbl)))

!(test (curtis-pair-fst (result)) (N))
!(test (curtis-table-failures (curtis-pair-snd (result))
                              (outputs) (vars) 0)
       0)

!(println! (Cons DISJUNCTION (Cons (N) (Cons (result) Nil))))
