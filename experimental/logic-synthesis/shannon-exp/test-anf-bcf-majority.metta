;; Majority benchmark for the generic Shannon recursion
;; ====================================================
;;
;; Counterpart of test-anf-mobius-majority.metta and
;; test-bcf-majority.metta.  The same table is transformed to ANF and to
;; BCF through the one Shannon recursion.  The BCF contains every prime
;; implicant, including consensus terms that a minimal sum deletes, so it
;; is generally the larger of the two answers.  At N = 6 the two happen
;; to coincide; N = 5 shows the difference (15 ANF cubes, 10 BCF primes).

!(import! &self ./anf-bcf.metta)
!(import! &self ./benchmarks.metta)

(= (N) 5)

!(println! ANF)
!(println! (anf-shannon (variableList 1 (N)) (buildMajorityTable (N))))
!(println! BCF)
!(println! (bcf-shannon (variableList 1 (N)) (buildMajorityTable (N))))
!(test (bcf-shannon (variableList 1 (N)) (buildMajorityTable (N)))
       (bcf (variableList 1 (N)) (buildMajorityTable (N))))
