;; Parity benchmark for the generic Shannon recursion
;; ==================================================
;;
;; Counterpart of test-anf-mobius-parity.metta and test-bcf-parity.metta.
;; Parity is the opposite of disjunction:
;;
;;   ANF: N + 1 cubes (the constant plus one cube per variable);
;;   BCF: 2^(N-1) cubes, one per ON minterm, because no larger cube is an
;;        implicant of parity.
;;
;; The default (N) is therefore kept small on the BCF side.

!(import! &self ./anf-bcf.metta)
!(import! &self ./benchmarks.metta)

(= (N) 6)

!(println! ANF)
!(println! (anf-shannon (variableList 1 (N)) (buildParityTable (N))))
!(println! BCF)
!(println! (bcf-shannon (variableList 1 (N)) (buildParityTable (N))))
!(test (bcf-shannon (variableList 1 (N)) (buildParityTable (N)))
       (bcf (variableList 1 (N)) (buildParityTable (N))))
