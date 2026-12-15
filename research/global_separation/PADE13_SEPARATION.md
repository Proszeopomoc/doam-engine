# 13-adic Pade separation audit (2026-12-15)

Return to the original New Hard order-six problem, no solver engine
development, no Actions. Existing archive L>=2^37767 and strict
Galois 183/183 remain unchanged. The full analytic identification
v13(n-gamma13)=n at a hypothetical zero is a prior mathematical
argument, not an end-to-end Lean theorem.

## Checked conditional endgame

If r is the actual root residue modulo M=13^k and two integer pairs
(a,b),(c,d) satisfy M|br-a, M|dr-c, ad-bc!=0, and all four
absolute values <=H, then no integer n congruent to r modulo M
can satisfy H*(|n|+1)<M. Both b*n-a and d*n-c would be
multiples of M of smaller magnitude and hence zero.
For an original gate n=4j with j>=1, take M=13^(4j),
H=13^(3j); 4j+1<13^j. Such a certificate at each applicable
index suffices to exclude a zero, under the exact contact premise.
This is a sufficient criterion, not a proof of certificate existence.
Indeed small residues force every pair within this box to be
dependent, as also proved in Lean. Lattice existence alone does not
guarantee two independent short approximants.

Pade13Separation.lean: all seven statements pass pinned Lean 4.34.1,
only standard axioms, no sorryAx. The earlier failed compile was
fixed by explicit divisibility witnesses and a Nat cast reduction.
The proof is independent of the prior machinery.

## Direct implicit-series Pade experiment

Use the actual split-13 unit expression, a=8-i, b=-4+7i,
C=34*a^4, D=(4+i)*b^4, da=a^48-1, db=b^48-1.
At the embedding i=5 mod13, both da,db vanish mod13.
Formally solve over Q(i)[[z]]
  4+48*t(z)+C*(1+z*da)^t(z)+D*(1+z*db)^t(z)=0.
The constant t0=-(4+C+D)/48; each next coefficient is determined
by 48*t_j plus the previously determined coefficients.
Use the formal binomial expansion, verified through degree 8.
The index series is s(z)=4+48*t(z). Compute diagonal [m/m]
Pade via exact Gaussian rational linear systems, m=1,2,3,4.
Evaluate at z=1, clear denominators, cancel Gaussian gcd.
Verify residual contact using archived split root residue r mod
13^2048 and J^2=-1, J=5 mod13; no new Hensel digits. Check the
original unit expression with retained torsion phase.
Adjacent approximants have nonzero determinants.

m | residual v13 | max squared Gaussian coefficient norm bit length
1 | 3 | 592
2 | 5 | 1708
3 | 7 | 3389
4 | 9 | 5634

All denominators are units at the chosen embedding. For Gaussian
integer coefficients, 13^k divides the squared norm of b*n-a when
the residual vanishes mod the selected Gaussian prime power.
A sufficient bound is max(N(a),N(b))*(|n|+1)^2<13^k.
None of the four approximants even meets max(N(a),N(b))<13^k.
So this direct construction is ineffective at the tested orders.
Do not infer an all-order lower bound on Pade heights from four
examples. These are Q(i) approximants, not rational ones.
Their exact finite experiment is Python, not kernel-certified.

## Rational lattice comparison

At the existing residue modulo 13^2048, exact two-dimensional
Gauss reduction of basis (M,0),(r,1) gives two independent integer
pairs. Determinant magnitude M, both congruences, and
H^4<=13^(3*2048) checked exactly. Max coordinate bit length 3790;
explicit exclusion limit floor((M-1)/H)-1 has 3790 bits. This is
well below the old archive L, so no additional index exclusion.
This uses known finite digits, not a uniform Pade construction.

The real missing result is a constructive uniform height bound
for independent approximants using this specific exponential
equation, or an alternative effective separation theorem. Do not
increase the Pade order or finite precision merely to claim
global progress. No new upper/lower index bound obtained.

Reproduce: python pade13_experiment.py; compile Pade13Separation.lean
with pinned Lean and Mathlib. Report includes exact coefficient
pairs and finite lattice basis. All changes local and archived
on GitHub without Actions.
