# New Hard order-6 — authoritative proof checkpoint

2026-12-14. Read this file before continuing. ORBITAL_RETURN.md is the
historical research log, not a second plan. Scope: the single sequence
u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n).
Initial terms 76,499,4134,37393,228720,1799543.
Do not conflate this with Former Hard order-6.

## Fixed verified baseline

- GaloisTraceCandidate.lean: commit 97d2500d3370b06bd22ebb5909543eedde58149f,
  blob 201a6f19f999da6d391adaaf600903f2c1414d72, CI 49280578610:
  122/122 standard-axiom audit PASS, no sorryAx.
- OrbitalUpperProbe.lean: blob 53153144011ed57a376cd8aee41e1cc5ebfb6430,
  CI 49276347850: 4/4 PASS. The orbital gap is a visible hypothesis,
  NOT an established inequality.
- Older exact orbital/contact results:
  Proszeopomoc/skolem-new-hard-order6,
  audits/20261213_lean4_hard6_exact_contact/ExactContact.lean,
  RETRY_VERIFICATION.txt: LEAN_EXIT=0, standard axioms.
  exact_norm_contacts and exact_norm_not_next.
- Arithmetic lower cutoff L=r+256M, 11370 digits,
  floor(log2 L)=37767. ConcreteArchiveNative uses native_decide
  (compiler-trusted, not a standard-axiom-only certificate).
  The previous explicit EffectiveABC tower upper cutoff is far above L.
  These bounds are not a completed solution.

## A. Algebra / rationality (first stage)

Keep the coordinates distinct:
  t7 = unique zero of hardMahlerF in Z_7.
  gamma7 = 4+48*t7 (index coordinate).
  gamma5, gamma13 = roots of the *unit-part* interpolations G_5, G_13.
They are three different objects.

hard_mahler_rational_index_reduction, hard_unique_zero_irrational_iff
and hard_rational_root_orbital_target establish:
  gamma7 rational iff an actual natural zero exists;
  if rational, gamma7=n>0, n=100 mod336, all twists are trivial.
The earlier integer gates n=2164 mod3120 (48,5,13 combined) and
n=2 mod17 further imply n=142564 mod371280. These combined residues
were checked exactly; the combined statement has not been separately
formalized in the 122-theorem file. The huge archived lower certificate
is stronger; this is only an explicit small-gate consolidation.

Recovered mathematical arguments (not a complete Lean formalization)
for irrationality of gamma5 and gamma13 in
audits/20261213_hard6_padic_irrationality/{audit.py,report.json} in
skolem-new-hard-order6. Positive rational roots of the two-unit-part
interpolations become positive integers by algebraic integrality,
then their common Gaussian prime forces v_p(n)>=n, impossible.
Negative rational roots and zero are separately excluded there.
This argument does not apply to the four-term full interpolation.

### Direct algebra test: valuation obstruction exhausted

Let the ordered roots be A,Abar,B,Bbar and coefficients
34,34,4+i,4-i. In the surviving positive integer branch every term
belongs to Q(i); tracing over a cyclotomic extension only multiplies
the original equation. There is no nontrivial radical character left.

For a hypothetical n on the above small gates, a contradiction from
a unique least valuation in n+sum_j c_j lambda_j^n=0 is unavailable
at every finite Gaussian prime:
- Above 5,13: precisely two exponential terms are units, and n is
  a unit. The minimal valuation 0 is attained three times.
- Above 17: all roots are units, 34 is divisible by both primes,
  and exactly one of 4+i,4-i is a unit at each prime. Since n=2 mod17,
  the minimal valuation 0 is attained twice.
- Above 2: both 4+i,4-i are units, the roots have odd norm, and
  n and 34 are nonunits. The minimum occurs twice.
- Other primes: all four exponential terms are units (coefficients
  have prime support only over 2,17 and roots only over 5,13).
  At least four terms attain the minimum.

Exact residue audit: root unit flags at i=2,3 (mod5) and i=5,8
(mod13) are respectively 0101,1010,0110,1001.
At i=4,13 (mod17) coefficient unit flags are 0010,0001.
A^48=Abar^48=B^48=Bbar^48=1 mod17; correction at n=4 is 15 mod17,
so n=2 mod17 is necessary. All checks used exact integer arithmetic.
This is a mathematical limitation of the *unique-minimum* argument,
not a proof against all algebraic methods. No new Lean theorem claimed.

Status A: rational noninteger and nonpositive cases are closed.
The positive integer case remains open. No evidence that gamma7
is rational, and no proof that gamma7 is irrational.
Do not repeat field embeddings, twist elimination, or finite digits
as a supposed proof of irrationality.

## B. Orbital step (after A)

At a genuine zero the discarded nonunit terms at p=5 or 13 do not
vanish. The full sequence at integers is u(n)=G_p(n)+E_p(n).
Then G_p(n)=-E_p(n), not zero. Thus irrationality of gamma5, gamma13
does not contradict gamma7=n being integral.

The archived exact_norm_contacts theorem proves the Gaussian norm
contact orders n+1 and n at 5 and 13 respectively. The archived
geometry_padic_equivalence report supplies the analytic isometry
argument converting these into
  v_5(n-gamma5)=n+1,  v_13(n-gamma13)=n
at a hypothetical zero. The full analytic bridge has not been
formalized end-to-end in Lean. In particular these are finite
contacts, not equality of roots in different p-adic fields.

Single concrete orbital obligation:
  exclude the 13-adic contact v_13(n-gamma13)=n on the surviving
  positive integer tail, using an independent effective separation.
In digits: if n has ell base-13 digits, a zero requires zeros in
positions ell,...,n-1 of gamma13 followed by a nonzero digit at n.
Irrationality gives infinitely many nonzero digits but gives no
uniform bound on the lengths of zero blocks.
The inverse-orbit equivalent uses the actual joint Gaussian powers
and their reconstructed norm, not arbitrary Gaussian vectors.
The alternative existing real-orbit sufficient bound is
  2*64^k*|Re(den(U^(2k))*V^(2k))| >=65^k
for n=2k on an adequate tail. It is not proved.

Do not re-run the old finite prefix, CRT, doubling, or affine
reflection tests. They do not address this obligation.
Advance only if an independent inequality, incompatible condition,
or actual zero is obtained. A new equivalence or a conditional
statement alone is not progress on the unresolved case.
If a proof is found, link it directly to the pinned 122-theorem
baseline and perform a strict axiom audit before claiming completion.

## Current decision

No final contradiction has been obtained in A or B. Keep the 122
theorems unchanged. This file records the precise distinction and
the single open task, without adding another research branch.
