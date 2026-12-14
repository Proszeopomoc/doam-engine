# Concrete closure target and universal angular bridge

Verified: Galois 183/183 strict, Mann arithmetic 7/7 strict,
angular bridge 16/16 strict (CI 49371381324, job 151944808723,
commit 79806ea49a532514aa44095a9d5a04a55e058809).
The latter includes the exact local order counterexample.
Integrated 997-smooth audit 49368966448 remains pending.

New candidate UniversalAngularSeed.lean, commit
6868105a3c6056b03f7c80379a4c3be9e522c6ab, CI 49372892863:
seven theorems deriving a common scalar seed S=p-1 or p+1,
Fermat and Bezout from primality p>997, using Mathlib and the
verified AngularFermatBridge. No new axiom. Compilation pending.
The theorem hard_all_large_primes aims to give an integer
r < (p+1)*p^e, p^e|r, and exact depth e of
T(r)^(p-1)-4^(p-1) at every hypothetical zero with p^e exactly
dividing j. This will remove the seed hypotheses, not prove
a global upper bound. No new prime search.

## Precise missing theorem for the original sequence

The already strictly audited hard_nonzero_iff_discrete_contact13
establishes the equivalence

    (forall n : Nat, hard n != 0) iff
    forall j >= 1,
      padicValInt 13 (norm (contactS13 (2+24*j))) < 4+48*j.

Explicit objects: U=2-i, V=3+2i, n=2*k,
W=den(U^n)*V^n, den(z)=34*z+(4-i)*conj(z),
S13=n+conj(W). Then N(S13)=n*u(n)+N(W).
N(W)=13^n*N(den(U^n)). For k>=26 the verified
contact13_arch_margin gives |n*u(n)|<13^n, hence
13^n|N(S13) iff u(n)=0; the norm is nonzero.
The exact missing estimate is v13(N(S13))<n on the
surviving tail. The archive excludes n<L, L>=2^37767,
with explicitly named native_decide certificates. An
effective estimate on that tail suffices. Irrationality
of a different unit-part root alone does not give this
estimate. No assumed p-adic separation is added as an axiom.

Equivalent targets: prove the unique 7-adic Mahler root
irrational; or independently show all zeros have n<2^37767.
A bound only on e, or only on the norm of the torsion sum
that depends on its unbounded order, is insufficient.
An argument ruling out large prime support can also close
the problem once joined to a verified finite support
certificate. The existing p=10007 witness shows why the
simplistic order-divisibility contradiction cannot work.

These are equivalent or sufficient targets, not claims of
having the estimate. Prioritize a genuinely effective bound
for the actual Gaussian contact or a global contradiction
using the all-prime identity. Do not extend finite tables as
a substitute for the missing argument. No estimate of
completion percentage or timeline.

UniversalAngularSeed.lean SHA256: be44798d1dd1ddb361e063bb49a6af3633dcfe4d30acdfd234530f0d5f951c6d
