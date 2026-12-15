;; Multiplexer across the Shannon specializations
;; =============================================
;;
;; One truth table, three specializations of shannon.metta:
;;
;;   ANF    -- the Möbius/deferred ANF formula
;;   BCF    -- all prime implicants, including cross-address consensus
;;   ROBDD  -- a multi-level ∧/∨/¬ formula via robdd-combine
;;
;; N is the address width; the inputs are a1, ..., aN, d0, ...,
;; d(2^N-1).  N=3 keeps all three outputs readable.

!(import! &self ./anf.metta)
!(import! &self ./bcf.metta)
!(import! &self ./robdd.metta)
!(import! &self ./benchmarks.metta)
!(import! &self ./test-robdd-utils.metta)

(= (N) 3)
(= (M) (multiplexInputs (N)))
(= (vars) (variableListMux 1 (M) (N)))
(= (outputs) (multiplexOutputList 0 (N) (M)))
(= (tbl) (, (inputList 0 (M)) (outputs)))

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
