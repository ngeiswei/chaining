;; Majority across the Shannon specializations
;; ==========================================
;;
;; One truth table, three specializations of shannon.metta:
;;
;;   ANF    -- the Möbius/deferred ANF formula
;;   BCF    -- all prime implicants, including consensus terms
;;   ROBDD  -- a multi-level ∧/∨/¬ formula via robdd-combine
;;
;; N=5 is a compromise: it is large enough for the BCF to differ from
;; the ANF, and small enough that all three answers remain readable.

!(import! &self ./anf.metta)
!(import! &self ./bcf.metta)
!(import! &self ./robdd.metta)
!(import! &self ./benchmarks.metta)
!(import! &self ./test-robdd-utils.metta)

(= (N) 5)
(= (vars) (variableList 1 (N)))
(= (outputs) (majorityOutputList 0 (N)))
(= (tbl) (, (inputList 0 (N)) (outputs)))

!(test (bcf-shannon (vars) (tbl))
       (bcf (vars) (tbl)))
!(test (robdd-test-check (robdd (vars) (tbl)) (outputs) (vars)) 0)
!(test (robdd-test-no-ite (robdd (vars) (tbl))) True)

!(println! ANF)
!(println! (anf-shannon (vars) (tbl)))
!(println! BCF)
!(println! (bcf-shannon (vars) (tbl)))
!(println! ROBDD)
!(println! (robdd (vars) (tbl)))
