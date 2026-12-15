;; Majority test for curtis.metta
;;
;; For N=3 the bi-decomposition finds the 5-literal factored form
;; (a∧b) ∨ (c∧(a∨b)), smaller than the 6-literal BCF.

!(import! &self ./curtis.metta)
!(import! &self ../shannon/benchmarks.metta)

(= (N) 3)
(= (vars) (variableList 1 (N)))
(= (outputs) (majorityOutputList 0 (N)))
(= (tbl) (, (inputList 0 (N)) (outputs)))
(= (result) (curtis-minimal (vars) (tbl)))

!(test (curtis-pair-fst (result)) 5)
!(test (curtis-table-failures (curtis-pair-snd (result))
                              (outputs) (vars) 0)
       0)

!(println! (Cons MAJORITY (Cons (N) (Cons (result) Nil))))
