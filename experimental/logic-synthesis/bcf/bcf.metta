;; Blake Canonical Form (BCF) of a complete truth table
;; ====================================================
;;
;; The Blake canonical form of a Boolean function is the disjunction of
;; all its prime implicants.  It is also called the complete sum of
;; prime implicants (Blake, "Canonical expressions in Boolean algebra",
;; 1937; Brown, "Boolean Reasoning", Chapter 3).  It is canonical up to
;; reordering of its terms, and it is not necessarily minimal: every
;; minimal sum of products is obtained from it by deleting terms, which
;; is a set-cover problem.
;;
;; The algorithm implemented here is the recursive multiplication
;; algorithm of Brown, "Boolean Reasoning", Section 3.6.1, Theorem
;; 3.6.1, equations (3.13)-(3.18).  For a variable x and the cofactors
;;
;;   f₀ = f[x := 0]        f₁ = f[x := 1]
;;
;; Shannon's expansion gives
;;
;;   f = (¬x ∨ f₁) ∧ (x ∨ f₀).
;;
;; Multiplying the two Blake canonical forms term by term, absorbing
;; the absorbed terms, and adding the surviving terms containing x or
;; ¬x yields BCF(f):
;;
;;   G = ¬x · BCF(f₀) ⊎ x · BCF(f₁)          (terms containing x or ¬x)
;;   H = BCF(f₀) × BCF(f₁)                    (term-by-term products)
;;
;;   BCF(f) = ABS(H) ⊎ ABSREL(G, ABS(H))
;;
;; where ABS deletes absorbed terms and ABSREL(P, Q) deletes from P the
;; terms absorbed by a term of Q.  No term of G absorbs another term of
;; G, and no term of G absorbs a term of H; so only absorption within H
;; and absorption of G-terms by H-terms are needed.
;;
;; Equivalently, in terms of prime implicants:
;;
;;   - x · p is a prime implicant of f exactly when p is a prime
;;     implicant of f₁ and p is not an implicant of f₀ (otherwise an
;;     x-free implicant covers x · p);
;;   - ¬x · p is a prime implicant of f exactly when p is a prime
;;     implicant of f₀ and p is not an implicant of f₁;
;;   - the x-free prime implicants of f are exactly the prime
;;     implicants of f₀ · f₁, which multiplication followed by
;;     absorption computes.
;;
;; The truth table is represented as in anf-mobius.metta:
;;
;;   (, (Cons 0 ... Nil) (Cons ⊤ ... Nil))
;;
;; The output column is read in minterm order: the first output is the
;; value at index 0, the second at index 1, and so on, the j-th
;; variable of the variable list standing for bit j of the index, so
;; the first variable is the least significant bit.  The variable list
;; must be ordered by increasing @< (and its variables distinct), so
;; that the literals of the cubes come out in the same order.  The table
;; must be complete, that is hold 2ⁿ outputs for n variables.  The index
;; column is not needed by the algorithm (it only fixes the row order,
;; which is already fixed by the convention above), but it is accepted
;; for compatibility with anf-mobius.metta.
;;
;; The formula is represented as
;;
;;   𝔽                     false, the empty disjunction
;;   𝕋                     true, the empty conjunction
;;   $v, (¬ $v)             literals
;;   (∧ $l $c)              cube, a right-associated conjunction
;;   (∨ $c $f)              disjunction, right-associated
;;
;; A cube is a right-associated conjunction of literals, with at most
;; one literal per variable, ordered by increasing variable under @<.
;; 𝕋 is the empty cube: it is the constant true (a cube with no
;; literal).  As in the ANF code, a cube of a single literal is that
;; literal alone, not (∧ $l 𝕋).  For instance, over the variables
;; x₁, x₂, x₃, the cube ¬x₁ ∧ x₃ is (∧ (¬ x₁) x₃).
;;
;; Every intermediate sum of products is kept in this representation.
;; bcf-primes does not build lists of cubes: it recurses over the truth
;; table and operates on formulas directly.  The only lists in the file
;; are the truth table itself (its output column, and the unused index
;; column), split into the even and odd entries at each step.

;; Dispatch on expressions
;; -----------------------
;;
;; A negative literal is an expression headed by ¬, a conjunction is an
;; expression headed by ∧, and a disjunction is an expression headed by
;; ∨.  A positive literal is the variable itself.
;;
;; The dispatch goes through the head of the expression rather than
;; through overlapping clauses.  In MeTTa every matching clause of a
;; function contributes a result, so
;;
;;   (= (bcf-var (¬ $v)) $v)
;;   (= (bcf-var $v) $v)
;;
;; would yield both x₁ and (¬ x₁) for (bcf-var (¬ x₁)).  The cases
;; therefore have to be made disjoint explicitly.

(= (bcf-conjunction? $c)
   (if (is-expr $c)
       (case (car-atom $c)
         ((∧ True)
          ($else False)))
       False))

(= (bcf-disjunction? $f)
   (if (is-expr $f)
       (case (car-atom $f)
         ((∨ True)
          ($else False)))
       False))

(= (bcf-negative? $l)
   (if (is-expr $l)
       (case (car-atom $l)
         ((¬ True)
          ($else False)))
       False))

;; The variable of a negative literal.  (Only called on (¬ $v).)
(= (bcf-neg-var (¬ $v)) $v)

;; The two parts of a cube that is a conjunction.  (Only called on
;; (∧ $l $c).)
(= (bcf-conj-fst (∧ $l $c)) $l)
(= (bcf-conj-snd (∧ $l $c)) $c)

;; The first term of a disjunction and the rest of it.  (Only called on
;; (∨ $c $f).)
(= (bcf-first-term (∨ $c $f)) $c)
(= (bcf-rest-terms (∨ $c $f)) $f)

;; Literals
;; --------

;; The underlying variable of a literal, positive or negative.  It is
;; used to order literals inside a cube.
(= (bcf-var $l)
   (if (bcf-negative? $l)
       (bcf-neg-var $l)
       $l))

;; The complement of a literal.
(= (bcf-complement $l)
   (if (bcf-negative? $l)
       (bcf-neg-var $l)
       (¬ $l)))

;; Is the literal positive?  (Used by the truth-table evaluation in the
;; tests.)
(= (bcf-positive? $l) (not (bcf-negative? $l)))

;; Cubes
;; -----

;; Conjoin a literal to a cube.  Conjoining to 𝕋, the empty cube, yields
;; the literal alone rather than (∧ $l 𝕋).
(= (bcf-conjoin $l $c)
   (if (== $c 𝕋)
       $l
       (∧ $l $c)))

;; Is the literal $l one of the literals of the cube $c?
(= (bcf-member $l $c)
   (if (== $c 𝕋)
       False
       (if (bcf-conjunction? $c)
           (or (== $l (bcf-conj-fst $c))
               (bcf-member $l (bcf-conj-snd $c)))
           (== $l $c))))

;; Does the cube $q cover the cube $p?  That is, is every literal of
;; $q also a literal of $p?  Since a cube denotes the set of minterms
;; satisfying all its literals, "q covers p" means that the minterms of
;; p are included in those of q, i.e. that the conjunction of p implies
;; the conjunction of q.  In particular 𝕋 (the empty conjunction)
;; covers every cube.
(= (bcf-covers $q $p)
   (if (== $q 𝕋)
       True
       (if (bcf-conjunction? $q)
           (and (bcf-member (bcf-conj-fst $q) $p)
                (bcf-covers (bcf-conj-snd $q) $p))
           (bcf-member $q $p))))

;; Insert a literal in a cube, keeping the literals ordered by variable
;; under @<.  A literal already present is not duplicated.  Inserting
;; the complement of a literal already present yields 𝔽: the product of
;; two conflicting literals is zero.
(= (bcf-insert-literal $l $c)
   (if (== $c 𝕋)
       $l
       (if (bcf-conjunction? $c)
           (let* (($d (bcf-conj-fst $c))
                  ($r (bcf-conj-snd $c)))
             (if (== (bcf-var $l) (bcf-var $d))
                 (if (== $l $d)
                     $c
                     𝔽)
                 (if (@< (bcf-var $l) (bcf-var $d))
                     (∧ $l $c)
                     (let* (($p (bcf-insert-literal $l $r)))
                       (if (== $p 𝔽)
                           𝔽
                           (∧ $d $p))))))
           (if (== (bcf-var $l) (bcf-var $c))
               (if (== $l $c)
                   $c
                   𝔽)
               (if (@< (bcf-var $l) (bcf-var $c))
                   (∧ $l $c)
                   (∧ $c $l))))))

;; The product of two cubes: their conjunction if they do not conflict,
;; 𝔽 otherwise.  The literals of the second cube are inserted one by one
;; into the first, which keeps the result ordered.
(= (bcf-cube-product $a $b)
   (if (== $a 𝔽)
       𝔽
       (if (== $b 𝔽)
           𝔽
           (if (== $b 𝕋)
               $a
               (if (bcf-conjunction? $b)
                   (let* (($p (bcf-cube-product $a (bcf-conj-snd $b))))
                     (if (== $p 𝔽)
                         𝔽
                         (bcf-insert-literal (bcf-conj-fst $b) $p)))
                   (bcf-insert-literal $b $a))))))

;; Formulas
;; --------
;;
;; A formula is either 𝔽, a cube, or a disjunction (∨ $c $f).  The
;; operations below traverse that structure directly; none of them
;; converts a formula into a list of cubes.

;; Add a cube in front of a formula, normalizing 𝔽 away: the
;; disjunction of a cube and 𝔽 is the cube.
(= (bcf-disjoin-cube $c $f)
   (if (== $f 𝔽)
       $c
       (∨ $c $f)))

;; The disjunction of two formulas, the terms of $f followed by the
;; terms of $g.
(= (bcf-merge-formulas $f $g)
   (if (== $f 𝔽)
       $g
       (if (bcf-disjunction? $f)
           (bcf-disjoin-cube (bcf-first-term $f)
                             (bcf-merge-formulas (bcf-rest-terms $f) $g))
           (bcf-disjoin-cube $f $g))))

;; Does a term of the formula $f cover the cube $c?
(= (bcf-covered-by-formula $f $c)
   (if (== $f 𝔽)
       False
       (if (bcf-disjunction? $f)
           (or (bcf-covers (bcf-first-term $f) $c)
               (bcf-covered-by-formula (bcf-rest-terms $f) $c))
           (bcf-covers $f $c))))

;; Remove from the formula $f every term covered by the cube $c.
(= (bcf-drop-covered-by-formula $c $f)
   (if (== $f 𝔽)
       𝔽
       (if (bcf-disjunction? $f)
           (let* (($d (bcf-first-term $f))
                  ($r (bcf-drop-covered-by-formula $c (bcf-rest-terms $f))))
             (if (bcf-covers $c $d)
                 $r
                 (bcf-disjoin-cube $d $r)))
           (if (bcf-covers $c $f)
               𝔽
               $f))))

;; Absorption: keep only the maximal terms, deleting every term covered
;; by another one.  Inserting the terms one after the other also removes
;; duplicates, so the result is the unique maximal antichain.
;;
;; Absorption is the ABS operator of Brown, equation (3.15): ABS(F) is
;; the formula obtained from F by deleting all absorbed terms.
(= (bcf-absorb $f)
   (if (== $f 𝔽)
       𝔽
       (if (bcf-disjunction? $f)
           (let* (($c (bcf-first-term $f))
                  ($r (bcf-absorb (bcf-rest-terms $f))))
             (if (bcf-covered-by-formula $r $c)
                 ;; $c is absorbed by a term already kept.
                 $r
                 ;; Keep $c, and drop the terms it absorbs.
                 (bcf-disjoin-cube $c (bcf-drop-covered-by-formula $c $r))))
           $f)))

;; Prefix a literal to every term of a formula: the sum ¬x · P or
;; x · P.
(= (bcf-prefix-formula $l $f)
   (if (== $f 𝔽)
       𝔽
       (if (bcf-disjunction? $f)
           (bcf-disjoin-cube (bcf-conjoin $l (bcf-first-term $f))
                             (bcf-prefix-formula $l (bcf-rest-terms $f)))
           (bcf-conjoin $l $f))))

;; ABSREL(P, Q): delete from the formula P the terms covered by a term
;; of the formula Q.  This is the relative absorption operator of Brown,
;; defined just before equation (3.18).
(= (bcf-absrel-formula $f $g)
   (if (== $f 𝔽)
       𝔽
       (if (bcf-disjunction? $f)
           (let* (($c (bcf-first-term $f))
                  ($r (bcf-absrel-formula (bcf-rest-terms $f) $g)))
             (if (bcf-covered-by-formula $g $c)
                 $r
                 (bcf-disjoin-cube $c $r)))
           (if (bcf-covered-by-formula $g $f)
               𝔽
               $f))))

;; The products of the cube $c with every term of the formula $g,
;; leaving out the conflicting (zero) products.
(= (bcf-products-with-term $c $g)
   (if (== $g 𝔽)
       𝔽
       (if (bcf-disjunction? $g)
           (let* (($d (bcf-first-term $g))
                  ($p (bcf-cube-product $c $d))
                  ($r (bcf-products-with-term $c (bcf-rest-terms $g))))
             (if (== $p 𝔽)
                 $r
                 (bcf-disjoin-cube $p $r)))
           (let* (($p (bcf-cube-product $c $g)))
             (if (== $p 𝔽)
                 𝔽
                 $p)))))

;; The term-by-term product of two formulas.
(= (bcf-products-formula $f $g)
   (if (== $f 𝔽)
       𝔽
       (if (== $g 𝔽)
           𝔽
           (if (bcf-disjunction? $f)
               (bcf-merge-formulas
                  (bcf-products-with-term (bcf-first-term $f) $g)
                  (bcf-products-formula (bcf-rest-terms $f) $g))
               (bcf-products-with-term $f $g)))))

;; Insert a cube in a formula whose terms are sorted by @<.
(= (bcf-insert-term $c $f)
   (if (== $f 𝔽)
       $c
       (if (bcf-disjunction? $f)
           (if (== $c (bcf-first-term $f))
               $f
               (if (@< $c (bcf-first-term $f))
                   (∨ $c $f)
                   (bcf-disjoin-cube (bcf-first-term $f)
                                     (bcf-insert-term $c (bcf-rest-terms $f)))))
           (if (== $c $f)
               $f
               (if (@< $c $f)
                   (∨ $c $f)
                   (∨ $f $c))))))

;; Sort the terms of a formula by @<, so that the formula is canonical.
(= (bcf-sort $f)
   (if (== $f 𝔽)
       𝔽
       (if (bcf-disjunction? $f)
           (bcf-insert-term (bcf-first-term $f)
                            (bcf-sort (bcf-rest-terms $f)))
           $f)))

;; Splitting the truth table
;; -------------------------

;; Entries at even positions: the points whose least significant index
;; bit is reset.  As in anf-mobius.metta, the list is assumed to have an
;; even number of entries.
(= (bcf-evens Nil) Nil)
(= (bcf-evens (Cons $x (Cons $y $rest))) (Cons $x (bcf-evens $rest)))

;; Entries at odd positions: the points whose least significant index
;; bit is set.  The list is assumed to have an even number of entries.
(= (bcf-odds Nil) Nil)
(= (bcf-odds (Cons $x (Cons $y $rest))) (Cons $y (bcf-odds $rest)))

;; The Blake canonical form
;; ------------------------
;;
;; bcf-primes is recursive over the truth table, and returns the
;; disjunction of prime implicants directly: every intermediate result is
;; a formula.  It splits the output column along the least significant
;; variable into the cofactors f₀ (even positions, x = 0) and f₁ (odd
;; positions, x = 1), computes their prime implicants, and combines them
;; as in Brown's equations (3.15)-(3.18):
;;
;;   H = BCF(f₀) × BCF(f₁)                (x-free primes)
;;   G = ¬x · BCF(f₀) ⊎ x · BCF(f₁)        (primes containing x or ¬x)
;;
;; A term x · p of G is dropped when p is already an implicant of f₀,
;; because then an x-free implicant covers x · p; symmetrically for
;; ¬x · p.  This is the ABSREL of G by ABS(H).  Finally the surviving
;; candidates are absorbed (ABS) and sorted, so that the result is in
;; canonical order.
;;
;; Base case: a single output with no variable left.  The constant true
;; has the empty cube 𝕋 as its only prime implicant; the constant false
;; has none.  (A single output with variables left would describe an
;; incomplete truth table, which this function deliberately does not
;; support.)
(= (bcf-primes Nil (, $indices (Cons $o Nil)))
   (if (== $o ⊤)
       𝕋
       𝔽))

(= (bcf-primes (Cons $v $vs) (, $indices (Cons $o₀ (Cons $o₁ $os))))
   (let* (;; the two cofactor tables
          ($f₀ (bcf-primes $vs (, $indices (Cons $o₀ (bcf-evens $os)))))
          ($f₁ (bcf-primes $vs (, $indices (Cons $o₁ (bcf-odds $os)))))
          ;; x-free prime implicants
          ($h (bcf-absorb (bcf-products-formula $f₀ $f₁)))
          ;; primes containing the split variable
          ($g₀ (bcf-prefix-formula $v (bcf-absrel-formula $f₁ $f₀)))
          ($g₁ (bcf-prefix-formula (¬ $v) (bcf-absrel-formula $f₀ $f₁))))
     (bcf-sort (bcf-absorb (bcf-merge-formulas $h (bcf-merge-formulas $g₀ $g₁))))))

;; bcf is the public entry point: the same disjunction of prime
;; implicants, under the name of the normal form.  bcf-primes is the
;; recursion itself, so that its result can be read as "the prime
;; implicants of the truth table", already as a formula.
(= (bcf $vars $table)
   (bcf-primes $vars $table))
