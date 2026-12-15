;; Multiplexer test for curtis.metta
;;
;; N is the address width; N=1 gives a 2:1 multiplexer with variables
;; a1, d0, d1.  Larger N is supported by the code but the exhaustive
;; decomposition search grows quickly.

!(import! &self ./curtis.metta)
!(import! &self ../shannon/benchmarks.metta)

(= (N) 1)
(= (M) (multiplexInputs (N)))
(= (vars) (variableListMux 1 (M) (N)))
(= (outputs) (multiplexOutputList 0 (N) (M)))
(= (tbl) (, (inputList 0 (M)) (outputs)))
(= (result) (curtis-minimal (vars) (tbl)))

;; The minimal form is (a1∧d1) ∨ (¬a1∧d0), four literals.
!(test (curtis-pair-fst (result)) 4)
!(test (curtis-table-failures (curtis-pair-snd (result))
                              (outputs) (vars) 0)
       0)

!(println! (Cons MULTIPLEX (Cons (N) (Cons (result) Nil))))
