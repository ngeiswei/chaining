;; Multiplexer benchmark for the generic Shannon recursion
;; =======================================================
;;
;; Counterpart of test-anf-mobius-multiplex.metta and
;; test-bcf-multiplex.metta.  N is the address width, so the number of
;; inputs is M = N + 2^N.  The variable list is a1, ..., aN,
;; d0, ..., d(2^N-1); it stays in increasing @< order for N <= 3.
;;
;; The BCF is larger than the minimal 2^N-term sum: it also contains
;; consensus terms spanning several addresses (for N = 2, for instance,
;; a cube combining two data wires when both selected wires are True).

!(import! &self ./anf-bcf.metta)
!(import! &self ./benchmarks.metta)

(= (N) 3)
(= (M) (multiplexInputs (N)))

!(println! ANF)
!(println! (anf-shannon (variableListMux 1 (M) (N))
                        (buildMultiplexTable (N) (M))))
!(println! BCF)
!(println! (bcf-shannon (variableListMux 1 (M) (N))
                        (buildMultiplexTable (N) (M))))
!(test (bcf-shannon (variableListMux 1 (M) (N)) (buildMultiplexTable (N) (M)))
       (bcf (variableListMux 1 (M) (N)) (buildMultiplexTable (N) (M))))
