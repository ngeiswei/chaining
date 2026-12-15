;; Disjunction across the Shannon specializations
;; =============================================
;;
;; One truth table, three specializations of shannon.metta:
;;
;;   ANF    -- the exclusive sum of every non-empty conjunction
;;   BCF    -- the N atomic prime implicants
;;   ROBDD  -- a multi-level ∧/∨/¬ formula via robdd-combine
;;
;; N=6 keeps the ANF side readable (63 cubes); the BCF and ROBDD sides
;; are small.

!(import! &self ./anf.metta)
!(import! &self ./bcf.metta)
!(import! &self ./robdd.metta)
!(import! &self ./benchmarks.metta)
!(import! &self ./test-robdd-utils.metta)

(= (N) 6)
(= (vars) (variableList 1 (N)))
(= (outputs) (disjunctionOutputList 0 (N)))
(= (tbl) (, (inputList 0 (N)) (outputs)))

;; The generic BCF specialization agrees with the direct BCF.
!(test (bcf-shannon (vars) (tbl))
       (bcf (vars) (tbl)))

;; The ROBDD specialization matches the truth table and contains no ite.
!(test (robdd-test-check (robdd (vars) (tbl)) (outputs) (vars)) 0)
!(test (robdd-test-no-ite (robdd (vars) (tbl))) True)

!(println! ANF)
!(println! (anf-shannon (vars) (tbl)))
!(println! BCF)
!(println! (bcf-shannon (vars) (tbl)))
!(println! ROBDD)
!(println! (robdd (vars) (tbl)))
