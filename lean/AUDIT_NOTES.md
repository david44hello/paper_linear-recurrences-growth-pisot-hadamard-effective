# Proofs and scope

Only the coefficient descent theorem is compared. Its algebraic hypotheses are explicit. The solution does not import the conditional companion.

## Why one nonzero value is sufficient for coefficient descent

Fix an automorphism of L over K. At each index its value on the sum equals the original value times one of the finitely many d-th roots of unity. At a zero value one may choose the color 1. Mathlib’s van der Waerden theorem supplies a same-color arithmetic progression as long as the number of bases. The positive stride preserves distinctness of the bases raised to that stride, because a collision would make a ratio torsion. The resulting Vandermonde system forces the same scalar relation on each coefficient. The single nonzero value in K forces that scalar to equal 1. The fixed-field theorem finishes the descent. This proof applies in arbitrary characteristic. It begins in the algebraic-progression branch, after the identity for all powered values has been established.

## Supporting library result on the integrality window

In the quotient by a prime ideal power of exponent e, a base in the prime ideal has zero n-th power as soon as n ≥ e. All other bases are units. Their orders divide the cardinality of the quotient’s unit group. The polynomial factors also repeat because the common period is divisible by D. Intersecting the prime-power ideals recovers the principal denominator ideal. The implementation uses Mathlib’s Dedekind ideal factorization theorem for this last step. When the denominator is a unit, the prime list is empty, its maximum is zero, and the formula still holds. The statement concerns divisibility over R and defines its cutoff and period mathematically; implementing factorization algorithms for a particular field is separate.

## External input

The independent Apache-licensed formulation of the Subspace Theorem is shared with the companion norm-form formalization. LocalFrames records the selected independent linear forms, prime set and row heights. The local product uses the infinite-place multiplicities and normalized finite places. The projective logarithmic height divides by the absolute degree. The strict height threshold and bounded hyperplane height are those of Theorem 2.2 and Appendix A. The input is UNREFEREED. Its consequence for a point avoiding all bounded hyperplanes has the named hypothesis AnnouncedEffectiveSubspace. The source package neither imports nor distributes the external Lean file.

## Supporting arithmetic

The roots-of-unity period bound combines the degree of a cyclotomic subextension with the elementary inequality n ≤ 2 φ(n)². Coprime prime-power induction accounts for the factor at 2 exactly once. The power-subgroup argument applies to all field units. The denominator-clearing proof uses Mathlib’s bound for the natural denominator of a number-field element by its relative multiplicative height. Normalizing one projective coordinate to 1 leaves at most r−1 denominators.

For a two-term polynomial-exponential zero, Northcott finiteness makes the relative height of the nontorsion ratio positive. If the first polynomial vanishes at the index, its image under a complex embedding gives a Cauchy root bound. Otherwise the n-th power of the base ratio equals a quotient of the two evaluated polynomials up to sign. Expanding each polynomial and using the height of a sum gives an explicit linear-versus-logarithmic inequality. The result establishes a two-term vanishing bound with its own constants.
