# Logic Synthesis

Backward-chaining experiments to synthesize Boolean expressions in
various normal forms such as [algebraic normal
form](https://en.wikipedia.org/wiki/Algebraic_normal_form), given
partial or complete truth tables.

## Experiments

- [anf/](anf/) — Möbius transform of a complete truth table to algebraic
  normal form.
- [bcf/](bcf/) — recursive computation of the Blake canonical form
  (all prime implicants) from a complete truth table.
- [shannon/](shannon/) — one generic Shannon recursion specializing to
  ANF, BCF and a multi-level ROBDD, with the four disjunction,
  majority, parity and multiplex benchmarks.

- [curtis/](curtis/) — recursive Ashenhurst decomposition and two-block
  bi-decomposition for minimal factored forms (small exact-search prototype).
