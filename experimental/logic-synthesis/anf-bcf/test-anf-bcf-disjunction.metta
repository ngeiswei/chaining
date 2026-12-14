;; Disjunction benchmark for the generic Shannon recursion
;; =======================================================
;;
;; Counterpart of test-anf-mobius-disjunction.metta and
;; test-bcf-disjunction.metta.  The same complete truth table is fed to
;; the two specializations of the generic Shannon recursion:
;;
;;   ANF: 2^N - 1 cubes, because ANF is the exclusive sum of every
;;        non-empty conjunction.
;;   BCF: N cubes, the N atomic prime implicants.
;;
;; The two answers are therefore very different in size for the same
;; recursion.  Raise (N) to see the ANF side grow; the BCF stays N cubes.

!(import! &self ./anf-bcf.metta)
!(import! &self ./benchmarks.metta)

(= (N) 6)

!(println! ANF)
!(println! (anf-shannon (variableList 1 (N)) (buildDisjunctionTable (N))))
!(println! BCF)
!(println! (bcf-shannon (variableList 1 (N)) (buildDisjunctionTable (N))))
!(test (bcf-shannon (variableList 1 (N)) (buildDisjunctionTable (N)))
       (bcf (variableList 1 (N)) (buildDisjunctionTable (N))))
