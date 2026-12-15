;; Parity across the Shannon specializations
;; ========================================
;;
;; One truth table, three specializations of shannon.metta:
;;
;;   ANF    -- N+1 cubes
;;   BCF    -- 2^(N-1) minterm terms
;;   ROBDD  -- a multi-level ∧/∨/¬ formula via robdd-combine
;;
;; N=5 keeps the BCF and the expanded ROBDD formula manageable.  The
;; ROBDD recursion itself is compact, but without memoization repeated
;; cofactors are recomputed and the gate formula is not.

!(import! &self ./anf.metta)
!(import! &self ./bcf.metta)
!(import! &self ./robdd.metta)
!(import! &self ./benchmarks.metta)
!(import! &self ./test-robdd-utils.metta)

(= (N) 5)
(= (vars) (variableList 1 (N)))
(= (outputs) (parityOutputList 0 (N)))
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
