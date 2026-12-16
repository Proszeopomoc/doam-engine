# OCO inverse Mahler: reuse audit and all-order leading residue

2026-12-16. Fixed New Hard recurrence; no changed assumptions. Baseline 137 strict declarations in the current OCO audit, not a complete nonvanishing proof. Read BILANS_BADAN_20261215.md, MASTER_RESEARCH_PROTOCOL.md, PROOF_STATUS.md, PADE13_SEPARATION.md, CONTACT13_POLYNOMIAL_AUDIT.md, OCO_THREE_ROUTES.md, RESEARCH_QUEUE.md. Inventory indexes 85 older audits, but this pass did not re-read every source file. Do not equate inventory with exhaustive proof review.

## Recovered local work, not rerun

exceptional_primes/oco13_inverse_mahler.py and .json existed untracked on PC at the start of this task. 65 inverse differences at precision 13^80, orders 0..64. Original script checks each inverse value internally. Here read the existing JSON only, do not rerun inv(t) or generate new root digits. All 63 rows m=2..64 agree with the closed formula below, valuation m and residue -3*(11*(-1)^m+9*9^m) mod13. This is a check of the stored data, not independent replay of their raw inverse evaluations. Original files preserved unchanged and included in commit for reproducibility.

## New analytic derivation (not Lean-certified)

Write p=13, q=48, c=34*A^4, d=(4+I)*B^4 at the fixed 13-adic branch, lambda=log(A^48), mu=log(B^48). F(x)=4+q*x+c*exp(lambda*x)+d*exp(mu*x). Existing OCO13Mahler supplies c,d=11,9 mod p and lambda/p,mu/p=4,3 mod p (log(1+p*a)/p=a mod p). Let H=F^{-1}. Work on the closed unit disc: in the restricted power series algebra Z_p<T>, iteration h -> (T-4-c*exp(lambda*h)-d*exp(mu*h))/q is a contraction in the Gauss norm, since the nonconstant exponential coefficients lie in p*Z_p and q is a unit. Thus H is a restricted analytic function on the unit disc, with F(H(T))=T. Its values agree with the existing unique inverse on Z_p.

For m>=2, the ordinary inverse-derivative formula expresses H^(m) as a sum of rational monomials in F^(k)(H) for k>=2, divided by powers of F'(H). Each numerator has weight sum(k-1)=m-1, with integer coefficients. The single-factor term is -F^(m)(H)/(F'(H))^(m+1). This follows by induction from H'=1/F'(H): differentiating a numerator raises one k by one, and differentiating a denominator introduces a factor F''; differentiation in T also multiplies by 1/F'. Since v_p(F^(k))>=k for k>=2 and F' is a unit, every multiple-factor term has valuation >=m+1, the single-factor term has valuation >=m. Reducing the latter after division by p^m gives

H^(m)(0)/p^m = -q^(-m-1)*(11*4^m+9*3^m) mod p.

To pass from derivatives to forward differences, Taylor expansion gives Delta^m H(0)=sum_{k>=m} H^(k)(0) [X^k](exp(X)-1)^m. For k>m, p^(k-m)*[X^k](exp(X)-1)^m is in p*Z_p: expand (sum_{r>=0} p^r X^r/(r+1)!)^m and use v_p(p^r/(r+1)!)>=1 for r>=1. Thus all terms k>m are divisible by p^(m+1). The series converges by restricted analyticity (or the derivative bound and factorial estimate). The k=m coefficient is 1. Hence for every m>=2 the normalized inverse difference has the leading residue

Delta^m H(0)/p^m = -3*(11*(-1)^m+9*9^m) mod13.

Period at m mod6=0..5: 5,11,3,6,10,4, all nonzero. Therefore v13(Delta^m H(0))=m for all m>=2. This analytic proof is new in this audit, not a Lean theorem and not an independent separator.

## Why not repeat inverse computations

The inverse constant H(0)=tau13 is exactly the missing quantity. Translating H by an arbitrary p-adic constant preserves every positive forward difference, including their full values, while changing H(0). Such translated inverses correspond to different forward functions; this does not change or refute the actual fixed recurrence. It means that a proof using only positive inverse coefficients, their valuation pattern or their leading residues cannot bound zero blocks of H(0). The fixed F(0) relation must be used. The existing implicit Taylor/Pade experiment already uses the true constant; its height/contact ratio fails for orders 1..4. Existing polynomial lattice excludes degree<=16 and coefficient bound 2^440. Neither proves all-order impossibility. No new scans, no larger precision or Pade orders run in this audit.

## Gate for next task

Only continue this inverse route if a new argument controls the ordinary height of an approximant built from the fixed constant F(0), as a function of its 13-adic precision. For example, an explicit sequence of nonzero integer polynomials Q_h of controlled degree/height with Q_h(gamma13)=0 mod13^h and h near a hypothetical n would give a contradiction if 0<|Q_h(n)|<13^h; construction, nonzero evaluation and height bound all required. The archived conditional polynomial bridge and Pade separation lemmas are reusable; do not reprove them. If no such bound can be derived, record a blocker instead of increasing the count of equivalent conditions. No new excluded index, upper bound or Lean declarations in this task.
