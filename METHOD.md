# Exact criterion and limitations

Let u(n)=n+S(n), where S(n)=sum_j(c_j z_j^n + conjugate(c_j) conjugate(z_j)^n).
All coefficients and roots are in Z[i]; S(n) is an integer.

For an odd prime p not dividing the norm of any root, use the residue field
F_(p^2) for inert primes p=3 mod 4, or one of the two projections to F_p for
split primes p=1 mod 4. In the split case the chosen square root of -1 lifts
uniquely to each modulus p^a by Hensel's lemma (derivative 2i is a unit).
Reduction of a rational integer in either residue algebra detects its
ordinary p-divisibility.

All root phases are units with period dividing D=p^2-1 (inert) or p-1
(split). For a class r mod D partition the expanded roots by phase ratios in
the four Gaussian units. Choose a representative per group and define e_j
in {1,i,-1,-i} by z_j^r = e_j z_rep^r in the residue field. Require the exact
Gaussian-integer equation sum_j c_j e_j = 0 in each group (with conjugated
coefficients for conjugated roots).

For n>0 in that class, write n=p^k m with p not dividing m. In the residue
field the ratio (z_j/z_rep)^m raised to p^k equals e_j. Frobenius is bijective
and permutes the four Gaussian units, so the ratio equals e'_j with
(e'_j)^(p^k)=e_j. In the appropriate ring modulo p^(k+1), the lifted ratio
differs from e'_j by a multiple of p. The binomial theorem gives
(a+pb)^(p^k) = a^(p^k) modulo p^(k+1), by iterating the p-th power congruence.
Hence z_j^n = e_j z_rep^n modulo p^(k+1). Exact coefficient cancellation
implies S(n)=0 modulo p^(k+1). But n is nonzero modulo p^(k+1), so u(n) cannot
be zero. The same proof works in the chosen split projection, and integer
S(n) then has the asserted ordinary divisibility.

The finite modular gate uses the complete state (n mod M, z_j^n mod M)
and n mod D for every anchor prime. Require L divisible by M and each D,
and exact equality of all root states at s and s+L. A deterministic recurrence
then repeats that complete state throughout the tail. For each of L indices
in the checked window, either u(n) is nonzero modulo M or at least one
anchor class satisfies the exact cancellation criterion. The finite prefix
0<=n<s is checked directly. This proves nonvanishing for all n if the stated
premises hold. The period bound used by search is merely a candidate;
verification checks actual return, including nonunit roots modulo M.

## Verification levels

CertificateCore.lean formalizes the abstract periodic-window induction,
the local integer divisibility separator and the composition theorem.
The Frobenius/Hensel/binomial argument above and correspondence from the
Python verifier to all premises are mathematical arguments, not fully
formalized in Lean in this release. The Python certificate verifier is not
a trusted Lean kernel; tests are not a substitute for that missing work.

## Version 1.1 formalization update

LiftingCore.lean now proves the general Gaussian lifting, periodic phase alignment under explicit hypotheses and exact group cancellation. GeometryCore.lean proves the square obstruction. Split-prime Hensel construction and Python-to-Lean end-to-end reflection remain open. See RELEASE_V11.md.
