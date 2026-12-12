# Galois descent of coefficients of nondegenerate power sums

Let L/K be a finite Galois extension, d a positive integer and S(n) a sum
of terms cᵢ aᵢⁿ with coefficients in L and nonzero bases in K. For i ≠ j,
assume aᵢ/aⱼ has infinite multiplicative order. If S(n)ᵈ belongs to K for
every natural n and **some nonzero S(n) itself belongs to K**, then all
the coefficients belong to K.

The comparison is `SparseRecurrence.pisot_coefficient_descent`.
It covers only the descent in [Theorem 1.2, Section 4, Step 4, subcase B1](https://doi.org/10.5281/zenodo.25066979),
page 18, source lines 993–995.

## Why require a nonzero value in K?

Take K = ℚ, L = ℚ(√2), d = 2 and S(n) = √2(1 − 2ⁿ). The bases 1 and 2
have a ratio of infinite order. Every square S(n)² is rational, and
S(0) = 0 is rational too. Neither coefficient is rational. A zero value
therefore cannot replace the required nonzero value in K.

## The Lean argument

In [Descent.lean](SparseRecurrence/Descent.lean), each automorphism fixing K
takes each value of the sum to that value times a d-th root of unity.
At a zero value we may choose one. Use those roots as finitely many colors.
Mathlib supplies a monochromatic arithmetic progression of length equal
to the number of bases. The positive stride preserves distinctness of the
powered bases because no ratio of different bases has finite order.

Vandermonde independence now gives one common factor for the action on
all coefficients. The nonzero value in K forces that factor to be one.
The fixed-field theorem puts all coefficients in K. This progression
argument replaces the printed infinite-subsequence argument.

## Other results and checks

The finite-window divisibility test of Section 5, Case 2, lines 1160–1168,
remains a separate library result. The [claim map](CLAIM_MAP.tsv) also
lists the supporting bounds. The isolated companion takes the unrefereed
effective Subspace Theorem as an explicit assumption. The coefficient
descent does not use that assumption. The general decision algorithms
and effective sporadic-index bounds remain outside the formalization.

From this directory run `bash scripts/check.sh`. The file `PrintAxioms.lean`
covers the selected descent theorem and the separate period test.
`SupportingAxioms.lean` covers nine other declarations. With Comparator
installed, run `lake comparator --config=comparator.json`. Only the
descent statement in `RegistryChallenge.lean` has a deliberate placeholder.

The clean build passed with 11 axiom reports and one warning for that
placeholder. The selected theorem uses only `propext`, `Classical.choice`
and `Quot.sound`. Standard, external NanoDa 0.4.32 and paranoid comparison
all accepted this theorem.

Seven leaf modules passed an earlier replay. Their source files and build
inputs are unchanged. A separate check of the full library export covered
all 52 requested constants. The export contained 62,559 records including
dependencies, with SHA-256
`cdd17a6c752a8772213e64fc9907a027a8bca1f4301158649880b3411141b6f1`.

All seven export checker runs passed. Lean accepted the export in default
and paranoid modes. lean4lean checked 62,556 declarations. In verified mode,
con-leche and con-ron each accepted 62,559. Bundled NanoDa and standalone
NanoDa 0.4.32 each checked 64,748 with no typechecking errors and one
diagnostic while printing axioms. These two runs use the same implementation.
Declaration counts follow each tool's convention.
