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


## Radix 12/60 and reflection test (2026-12-14)

User requested the base-12/base-60 approach specifically for the
remaining 7-adic zero. Keep the 122-theorem baseline unchanged.

For b=10,12,60, gcd(b,7)=1. Each affine map x -> b*x+r is
a bijection of Z_7, and a 7-adic isometry. Therefore every
F(b*x+r) has one root (t7-r)/b. Rationality of each is equivalent
to rationality of t7. Even if r ranges over ordinary base-b digits,
these branches are not disjoint subsets of Z_7. Ordinary division
into digits does not give a new exclusion of the natural root.
The earlier 1/7 contraction is unaffected by this coordinate change.

Exact diagnostic: independently lift t7 by testing all seven
possible next digits of u(4+48*t) mod 7^k, k=1..128.
Exactly one lift at each step. t7 mod 7^8 = 1004103.
At precision 7^128, the least residue of t7 is
1341981970697627608722221922731195923565733139060061055279811354635107551502977957653502986751511787288482138.
All 10,12,60 affine branches respectively have a verified root
modulo 7^128; all are distinct in their own transformed coordinates.

A more meaningful radix change uses Q=b^ord_7(b)-1.
For b=10,12,60 the orders are 6,6,3 and Q is respectively
999999,2985983,215999, each of exact 7-adic valuation 1.
Each Q is a local uniformizer, so the 7-adic root has a unique
expansion in powers of Q with digits 0..6. Computing the first
128 such digits by recursive division and reconstructing modulo
7^128 gives exact agreement for all three choices.
First 20 digits (least significant first):
  base derived from 10: 26564621054603005314
  base derived from 12: 22562520136326326350
  base derived from 60: 26031663156346152414
Nonzero digit counts: 104,103,111 respectively. These are finite
diagnostics, not proofs of irrationality. In particular for Q>7
a positive integer need not have a terminating restricted-digit
Q expansion: 7 itself cannot be a finite sum of Q^j times digits
0..6. Thus one cannot apply the ordinary base-7 termination
criterion to these alternative digits.

Joint reflection: exact arithmetic gives
  Q12=12^12-1=8916100448255,
  Q60=60*(60^12-1)=130606940159999999999940.
Both have v_5=v_7=v_13=1. Hence one shared radix can organize
the three local precisions (each power adds one digit in each field).
But gamma5/gamma13 are distinct unit-part roots, not gamma7.
There is no continuous unital ring map Z_5 -> Z_7 or Z_13 -> Z_7
(since p^k tends to zero in Z_p and has 7-adic norm 1 for p=5,13).
Finite joint congruences are compatible by CRT; at a true zero
the split-prime contacts are finite, not equality of roots.
A change of radix cannot turn those contacts into equality.
No independent global separation or irrationality proof found.
No new Lean theorem claimed; no change of research scope.
Reference: Bacik et al., On the p-adic Skolem Problem, STACS 2026,
DOI 10.4230/LIPIcs.STACS.2026.8, for distinction between p-adic
zeros and integer zeros.


## Bidirectional orbital reflection checkpoint (2026-12-14)

User requested the same symmetry test in Lean, including inverse
direction. GaloisTraceCandidate.lean (122/122 PASS) unchanged.
Appended five candidate theorems to the existing OrbitalUpperProbe.lean,
commit 668bc053f8b950b88a51730e02140ed3cd8cfad0,
blob f05ddfe5f4378cdb6a3bbdbb9d23572761afba66.
CI 49288912538 launched; new proof audit pending at this checkpoint.

For n=2k write a=U^n, b=V^n, D(a)=34a+(4-i)conj(a).
The two ways to group the full four exponential terms into conjugate
pairs are W13=D(a)b and W5=a*conj(D(conj(b))).
Both give u(n)=n+W+conj(W). Swapping the split axes preserves this
FULL expression, not a single pair by itself.
Allow independent conjugation of a and b and both choices of grouping
(eight configurations). For each pair numerator W':
  841*65^n <= N(W') <= 1521*65^n.
If both exponents are reversed, the actual pair at -n has numerator
W' and denominator 65^n, by z*conj(z)=N(z).
Candidate no_same_index_isometric_transfer proves that for k>=1024
no vector of the same norm as W' equals -n or +n*65^n.
Thus an origin-centered isometry of one pair cannot turn the
hypothetical full zero into a unit-part zero at the same or negative
index. This does not exclude cancellation between both pairs or
non-isometric or index-changing transforms.

Independent exact arithmetic test: k=1,2,4,50,218,1024,1192,2048,
all eight configurations. 64/64 annulus and target comparisons PASS,
16/16 full decompositions PASS. These finite checks are not a Lean
proof or an all-index zero exclusion.

A stronger restriction already follows mathematically from the
archived Lean theorem exact_norm_contacts: at a hypothetical even
zero n, the 5-axis pair has squared norm 5^(n+1)*q, q=3 mod5.
Its valuation is odd. A nonzero rational scale changes the valuation
of squared norm by an even integer, and a rotation/reflection leaves
norm unchanged. Hence even a rational similarity centered at zero
cannot send this particular pair to a nonzero rational scalar at
that index: the squared norm of such a scalar has even valuation.
This deduction has not been separately formalized in the new module.
It does not rule out a transformation using a different center,
different index, or anisotropic map. No irrationality or upper
bound proved. Do not equate any of these transfer obstructions with
nonvanishing of the original full four-term sum.


## Screenshot audit: shared radix and cyclotomic Frobenius

Orbital CI 49289429492 completed: 9/9 PASS, standard axioms only.
Added only two shared-radix statements to GaloisTraceCandidate.lean
(commit 714e03f46626dfdc12874d15ee195fd2d191aa76), pending CI.
They certify v_p(Q)=1 and v_p(Q^k)=k for signed integer k, for
p in {5,7,13} and Q in {455,Q12,Q60}. The minimal positive scale
455=5*7*13 already has this property. Synchronization alone gives
no new relation between the different roots. For negative k the
powers lie in Q_p, not Z_p.

Corrections to screenshot claims:
- Q12=12^12-1=5*7*11*13*19*29*157*20593. In particular 37 and 313
  are not divisors of Q12. Zsigmondy does not say that extra primes
  exclude every possible zero of an unrelated recurrence.
- In Q(zeta60), Gal has order 16. Frob7 and Frob13 act by powers
  7 and 13, each order 4, with square 49 mod60. Their restrictions
  to Q(i) differ: conjugation for 7, identity for 13. Prime 5
  ramifies in Q(zeta60); it does not have a global unramified
  Frobenius there. In Q(sqrt5), 5 ramifies and 13 is inert.
- Any automorphism over Q fixes rational integers; it cannot send
  a prime over 7 to one over 5 or 13. The abelian cyclotomic Galois
  group also has trivial conjugation action on its own elements.
  Adding the 60th roots of unity does not erase the distinction.
  The common cyclotomic conductor for the previously used 48th
  roots and 60th roots is lcm(48,60)=240, not 60.
- The full interpolation retains all four terms at 7; at 5,13 the
  analytic unit parts have only two. Frobenius conjugation cannot
  transform the finite contacts into exact zero equalities.

Source: Bacik et al., On the p-adic Skolem Problem, STACS 2026,
DOI 10.4230/LIPIcs.STACS.2026.8; this paper does not claim that
the shared radix proves rationality or solves this instance.
No new independent separation or global zero exclusion established.


## Normalized contact and moving-center test (2026-12-14)

Shared-radix CI 49290098317, job 151655007534, completed:
124/124 PASS, standard axioms only. Both radix theorems verified.

Following the owner's request, test the proposed normalized profile
(1,infinity,0) rather than add another upper-bound method.
There is an immediate countermodel to a contradiction based only
on the three valuations: for any n and any allowed Q take
e5=5*Q^n, e7=0, e13=Q^n (all rational).
Before division their local valuations are (n+1,infinity,n);
after division by Q^n the errors are (5,0,1).
Thus the desired profile exists for every n. These are deliberately
NOT claimed to be errors of the actual analytic roots. This proves
only that the profile by itself has insufficient information.
In Lean encode the infinite valuation as e7=0, not as the value
of padicValRat at zero.

For the actual Gaussian powers at n=2k, use either split-axis
grouping W from the verified full_axis_decomposition. Put
w=W/Q^(2k), c=-k/Q^(2k). Then the exact complex identity is
  (2*c-w)-conj(w) = -u(2k)/Q^(2k).
Point reflection about the moving real center agrees with conjugation
if and only if the original sequence is zero. No additional
independent equation arises from this reflection in either grouping.
The normalization can be inverted because Q is nonzero.
A rotation by a quarter turn of w-c merely moves its imaginary
coordinate onto the real axis; it does not create an exact zero
of either unit-part interpolation.

Added two candidate Lean theorems in the existing
GaloisTraceCandidate.lean:
normalized_contact_profile_compatible,
normalized_moving_center_reflection.
Commit 5ac5c86d90f25b3c8a54f0194d26385843a76205,
blob 04a77e504d2d005b3a83240f0afabc52b1ddbe8c.
CI 49300568049 in progress at the time of this note.
No new independent separation, no proof of irrationality or global
upper bound. Do not treat the moving-center equivalence as progress
toward closure; it is an explicit audit of the proposed mechanism.
The next meaningful step would need a recurrence-specific constraint
on the actual local errors, not an arbitrary permutation of their
valuations. Preserve the verified baseline.


## Audit of the actual normalized contact implication

CI 49300568049 failed on the moving-center theorem only: unqualified
conj was resolved to Mathlib's star-ring map, not GlobalSeparation.conj.
normalized_contact_profile_compatible independently printed standard
axioms only. Fix commit fda296ec9b9911721efcd479816de1c8984f4d94
qualifies the Gaussian conjugation in the definition and simp list.
The repaired theorem needs a new successful audit.

The user's question is whether (1,infinity,0) really follows for
this recurrence. Independently re-read the archived exact_norm_contacts
and geometry_padic_equivalence proofs. The following is the mathematical
derivation, not yet an end-to-end Lean theorem.

Suppose u(n)=0; the existing gates give n=4 mod48, n=4 mod5,
n=6 mod13. Thus n=4 mod20 and n=4 mod12. Write U=2-i, V=3+2i.
At the split embeddings i=2 mod5 and i=5 mod13, the nonunit parts are
 E5=U^n*(34*V^n+(4+i)*conj(V)^n),
 E13=V^n*(34*U^n+(4-i)*conj(U)^n).
The corresponding full integer equation is u(n)=G_p(n)+E_p(n).
At p=5 use the lift i=7 mod25; U=20 mod25, V=17 mod25.
V^20=conj(V)^20=1 mod25 in this embedding, and the bracket at n=4
is 15 mod25. Hence v5(E5)=n+1 exactly.
At p=13 use the lift i=70 mod169; V=143 mod169, v13(V)=1.
U^12=conj(U)^12=1 mod13 and the bracket at n=4 is 2 mod13
(41 mod169 at n=4). Hence v13(E13)=n exactly.
These residues were independently checked by modular exponentiation.

The unit-part analytic maps G_p(x) are defined by the two unit
exponentials with parameter (x-4)/48. Their base 48th powers are
1 mod p, and 48 is a unit for p=5,13. Binomial interpolation is
1/p-Lipschitz in x for the exponential correction. Consequently
G_p=x+correction is an isometry by the ultrametric inequality,
and the corresponding negative-correction map is a contraction
of Z_p. At its unique zero gamma_p,
v_p(G_p(n))=v_p(n-gamma_p). Since u(n)=0 implies G_p(n)=-E_p(n),
the exact contacts are v5(n-gamma5)=n+1 and v13(n-gamma13)=n.
The full interpolation at 7 gives gamma7=n (index coordinate,
not the Mahler parameter t7).
Dividing these three errors by Q^n gives the claimed local profile.

Important: the three differences belong to three different fields.
The common rational factor Q^n is invertible in all three fields.
It does NOT identify the fields, or transport an analytic zero,
and imposes no cross-field equality. In the product of the three
fields the middle zero does not force the other coordinates zero.
The profile is a necessary consequence of a hypothetical actual
zero, not evidence that such a zero exists, and not a sufficient
condition based on valuations of arbitrary numbers. The previous
countermodel verifies only this last limitation. To finish the
proof the actual root-specific contact restriction remains needed.
No new nonvanishing or irrationality theorem claimed.


## Discrete 13-contact and exact 7-contact consolidation

Repaired CI 49301896705 (job 151696098613) completed:
EXPLICIT AXIOM AUDIT 126/126 PASS, standard axioms only.
This remains the pinned fully checked baseline (GaloisTraceCandidate.lean
blob 2edd88126443981a0ed2a0947962a55cea66051b).

The owner's question was whether infinite 7-adic contact has been
assumed or follows from other exact constraints. To avoid any
assumption about the analytic split-prime roots, use the actual
Gaussian vector S13 at each even n=2k:
  W = den(U^n)*V^n, S13=n+conj(W).
  N(S13)=n*u(n)+N(W).
  N(W)=N(den(U^n))*13^n.
At k>=26, |n*u(n)|<13^n. Proof: |Re W|<=39*65^k from
the existing norm upper bound; k<65^k and k<2^k give
|u(n)|<=80*65^k and |n*u(n)|<=160*130^k<169^k=13^n.
The final strict inequality follows by induction from k=26.
Thus 13^n divides N(S13) iff u(n)=0, without assuming
anything about gamma7 or gamma13. N(S13) is nonzero for k>=26:
otherwise this equivalence forces u(n)=0, so N(S13)=N(W)>0.
Consequently v13(N(S13))<n iff u(n) !=0 on the entire even tail.

Using the verified full 7-adic interpolation, for n=4+48*j,
j>=1, and its unique parameter root t7:
  13^n | N(S13) iff t7=j.
  v13(N(S13))<n iff t7!=j.
In index coordinates this is gamma7=n versus gamma7!=n, i.e.
infinite versus finite contact. No claim that infinity occurs.
Combining the verified gate n=4 mod48 and the checked n=4 case
gives the exact all-index criterion in hard_nonzero_iff_discrete_contact13.

Added ten candidate theorems to the existing GaloisTraceCandidate.lean
under the contact13_* names and hard_nonzero_iff_discrete_contact13.
First commit aae0d0e2e276f9813c2f425e69f7427767943821;
proof housekeeping commit 652c1d7e7ab4bebc823c420b8a8cdf6d842f2ea5,
blob 86e0a7ac4e8701df45ecbf32785fdafab1fe6ec0. Strict CI pending.
Exact independent Gaussian arithmetic diagnostic: 100 indices
n=4+48*j, j=1..100 (52..4804). Identity, divisibility, strict
archimedean margin and finite contact equivalence all PASS.
Maximum observed v13(N(S13))=2. These indices are already covered
by the older finite lower certificate; no new lower bound inferred.

Important scope: this integrates the DISCRETE Gaussian norm
criterion with the actual full 7-adic root. It does not construct
gamma5 or gamma13 in Lean, nor identify their local analytic errors
with these norms at all indices. The earlier exact norm contacts
at zeros (n+1,n) remain independently checked in ExactContact.lean.
No new independent uniform bound, no proof of irrationality or
global nonvanishing. The remaining target is the all-index inequality
v13(N(S13(n)))<n on the surviving tail, equivalently the original
open question. Do not treat this equivalence as its proof.


## Literature checkpoint: Bugeaud--Evertse S-parts

2017: Yann Bugeaud and Jan-Hendrik Evertse, S-parts of terms of
integer linear recurrence sequences, Mathematika 63, 840--851,
DOI 10.1112/S0025579317000298, arXiv:1611.00485,
Theorem 1.1 (PDF p.3). The theorem gives [a_k]_S <= |a_k|^epsilon
eventually for a nondegenerate integer LRS when
gcd(product of primes in S, recurrence coefficients)=1.
The threshold in this theorem is INEFFECTIVE, as the authors
explicitly state immediately after Theorem 1.1.

Application to our ACTUAL norm (not to u_n at its hypothetical zero):
Let n=2k and a_k=N(S13(k)), where W=den(U^n)*V^n, S13=n+conj(W).
Expansion:
  a_k = n*u(n) + 1173*65^n + 68*Re((4+i)*(39-52i)^n).
This is an integer LRS in k, with characteristic polynomial
  (X-1)^3 (X^2-126X+4225)^2 (X^2+66X+4225)^2
  (X-4225) (X^2+2366X+4225^2).
Degree 14, eight distinct roots; coefficients of the corresponding
exponential-polynomial terms are nonzero. The four Gaussian prime
coordinates (U,conj U,V,conj V) of their valuations are:
  1:             (0,0,0,0)
  63+16i:        (2,0,2,0)
  63-16i:        (0,2,0,2)
  -33-56i:       (2,0,0,2)
  -33+56i:       (0,2,2,0)
  4225:          (2,2,2,2)
  -1183-4056i:   (4,0,2,2)
  -1183+4056i:   (0,4,2,2)
All eight vectors distinct, so no quotient of distinct roots is
a root of unity. The constant-term polynomial is nonzero and the
root 1 ensures the polynomial modulo 13 is not X^14; at least one
recurrence coefficient is a 13-adic unit. Thus the S={13} case of
Theorem 1.1 applies. These are mathematical checks, not a fully
formalized proof of the literature theorem in Lean.

Take epsilon=1/2. Then eventually 13^(2*v13(a_k)) <= a_k.
For k>=26, a hypothetical zero at n=2k implies
  13^n | a_k,  a_k=N(W)<=1521*65^n<169^n=13^(2*n).
This contradicts the S-part inequality. Consequently there EXISTS
an eventual tail on which u(n) !=0 and v13(a_k)<n.
This is an unconditional mathematical asymptotic consequence of
the published theorem, not an effective cutoff or proof of no zero
at every index. In particular it cannot yet be joined to the finite
lower archive L (~10^11369). The older at-most-one-root result makes
existence of an unspecified upper bound unsurprising; the useful
specific new information is a literature-supported bound on the
NONZERO norm sequence even at a hypothetical zero of u(n).
Theorem 1.2's effective dominant-root assumption does not hold:
three roots have absolute value 4225 at the infinite place. Theorem
1.3 covers binary recurrences only. Theorem 1.4 requires a single
p-adic unit dominant root, absent here (at 13, 1 and two exponential
roots are units; at 5, at least 1 and two others are units; at all
other primes all roots are units). Moreover its stated S-part bound
does not give the needed exponent 1/2. The effective two-log bounds
(e.g. Kwok Chi Chim, JNT 266 (2025), 295--349, DOI
10.1016/j.jnt.2024.07.012) control differences of two powers, not
our three-term local sum including n. See also Bilu, arXiv:2501.16290v2,
Theorems 1.4/1.6 for the at-most-two-dominant-root limitation of
effective Skolem arguments at finite places.

Lean: CI 49305593732 failed on ambiguous sq_nonneg and missing
local Fact (Nat.Prime 7); the first three norm theorems separately
printed only standard axioms. Corrected both issues in commit
a33c44b3caf9e9489dce191231ee7a6c156a6e6c, CI 49307999293.
Appended two candidate theorems in commit
ef2cf4ac1eef6ff382114568955fc0a5d4d095bc:
  contact13_norm_lrs_form (the explicit expansion);
  contact13_from_half_Spart (local implication with hS explicit).
New CI 49308424370; pending when recorded. No external theorem
declared as an axiom. Full independent exact-arithmetic tests
for k=0..100: 101/101 expansions, 75/75 strict margins (k>=26),
8/8 distinct valuation vectors. No new finite lower cutoff.
The full Subspace Theorem and the Bugeaud--Evertse bound have
not been formalized in this project. The only task that would
close the gap is an effective estimate for this norm (with
explicit usable threshold), or direct all-index exclusion.


## Effective Baker--Yu applicability audit (2026-12-14)

Verified CI 49307999293 (job 151717573189) from the fixed
136-theorem revision: EXPLICIT AXIOM AUDIT 136/136 PASS, only
propext, Classical.choice, Quot.sound. In CI 49308424370 the
norm expansion contact13_norm_lrs_form separately passed the
same axiom check. The S-part adapter failed due to a missing
monotonicity side condition and rewriting both the norm and
its valuation exponent. Repair commit
d003de68ea2ea2aa62c8506577765790013ee692, blob
e826aa1f8b32f158b1f5409b602f5991f132320b.
CI 49314496335 launched; no new successful audit claimed yet.

Literature independently rechecked:
Bugeaud--Evertse, arXiv:1611.00485, pp.3--4, Theorems 1.1--1.4;
the authors' revised PDF at
https://pub.math.leidenuniv.nl/~evertsejh/16-LinRecBuEv.pdf,
p.8, proof of Theorem 1.2 explicitly uses a NONZERO difference
from the dominant term. Their Theorem 3.2 (Yu's p-adic
logarithmic-form bound) includes height factors.
Kwok Chi Chim, JNT 266 (2025), 295--349, DOI
10.1016/j.jnt.2024.07.012, gives effective bounds for the
difference of two powers, not this three-term cancellation.
Bacik et al., STACS 2026, DOI 10.4230/LIPIcs.STACS.2026.8,
does not provide an unconditional rationality decision.

Concrete calculation at the split embedding i=5 mod13:
A=8-i=3 mod13, B=-4+7i=5 mod13, c=4+i=9 mod13.
On n=4 mod48, A^n=3 and B^n=1 mod13.
At a hypothetical zero n=6 mod13, so the three residues of
G13(n)=n+34*A^n+c*B^n are (6,11,9).
The three pair sums are (4,2,7) modulo13, all nonzero.
Thus at the required high contact none of the proper nonempty
subsums is even divisible by 13. The small total sum cannot
be identified with a small two-term subsum.

A precise obstruction to the naive moving-base logarithmic
form: for n>0 even write
  A=conj(U)*conj(V), B=-U*conj(V),
  M_n=1+(4+i)/34*(U/conj(U))^n.
Then G13(n)/n = 1 + (34/n)*A^n*M_n.
At the Gaussian prime conj(U)=2+i above 5 the two terms
of M_n have valuations 0 and -n, because U and the
coefficient (4+i)/34 are units there. Consequently
  v_conj(U)(M_n)=-n,
  h(M_n)>=(n/2)*log 5
for the absolute logarithmic Weil height (degree 2).
The latter follows directly from the contribution of the
denominator ideal at that place. Although |M_n| in C is
between 1-sqrt(17)/34 and 1+sqrt(17)/34, its height is
linear, not logarithmic. Thus mere regrouping into a
multiplicative logarithmic form with this moving base
does not give a sublinear valuation bound by standard Yu
estimates. This is a mathematical height calculation, not
yet a separate Lean height theorem. It does NOT disprove
all possible Baker--Yu strategies.

Also test an apparent unique-dominant-root shortcut:
  b_k = a_k - 68 Re((4+i)*(39-52i)^(2k))
      = (2k)*u(2k) + 1173*4225^k.
It has the unique dominant root 4225. If u(2k)=0 then
b_k=1173*4225^k is supported on {3,5,13,17,23}.
However the equality is EXACTLY equality to the dominant
term, the case excluded at the logarithmic-form step in
the proof of Bugeaud--Evertse Theorem 1.2. Using that proof
to obtain an effective threshold for those exceptional
equalities is circular: it assumes away the Skolem
zeros of the residual sequence. The statement of the
theorem alone must not be used to claim such a bound.
No claim of a correction to the published theorem beyond
identifying this limitation of its proof.

Outcome: two natural reductions to available effective
estimates do not supply a usable cutoff. Do not invent
a constant, assume a small height of M_n, or add an
external theorem as an axiom. Keep the 136-theorem
verified baseline; the 138-theorem repair is solely the
already-planned S-part adapter. The next genuinely new
ingredient must control the full three-term contact
with an effective bound, rather than a pairwise form or
an artificially dominant term with the zero case removed.


## Effective matching audit — actual cross-pair cofactors

CI 49314496335 (job 151740675208): EXPLICIT AXIOM AUDIT
138/138 PASS; contact13_from_half_Spart uses only standard axioms.
Verified baseline blob e826aa1f8b32f158b1f5409b602f5991f132320b.

Read Bajpai--Bennett, Effective S-unit equations beyond three terms:
Newman's conjecture, Acta Arithmetica 214 (2024), 421--458,
DOI 10.4064/aa230725-14-9, arXiv:2308.05162, pp.2 and 7,
Theorems 1 and 6. The latter accommodates moving coefficients of
polynomial size in logarithmic height, so the coefficient n itself
is not the decisive obstruction. But S in their theorem contains
at most three places; our Gaussian field needs one complex and
four distinct finite places (over 5 and 13). Conjugation cannot
identify these places for the product formula. The theorem does
not apply directly.

More specifically, their matching step needs a pair whose sum
can be rescaled by an S-unit to give a coefficient of small height.
At n=4 mod240 (necessary at a zero by the already verified
mod48 and mod5 gates), write
  D_U=34 U^n+(4-i)conj(U)^n,
  D_V=34 conj(V)^n+(4-i)V^n.
Define a=N(D_U), b=N(D_V)/5.
Exact modular computation gives
  a=133 mod325,
  N(D_V)=190 mod325,
  b=38 mod65.
Hence gcd(a,65)=gcd(b,65)=1, and
  a>=841*5^n,  5*b>=841*13^n.
The Gaussian norm of a cross-pair grouped along V is 13^n*a;
along U it is 5^(n+1)*b. Conjugate pairs have the same norms.
For any Gaussian S-unit used to rescale either of these cross
pair sums, its rational norm has prime support only {5,13}.
The numerator of the reduced rational norm of the resulting
coefficient is therefore divisible by a or b respectively.
By h(N(c))<=2h(c), the logarithmic height of that coefficient
is at least (log a)/2 or (log b)/2, growing linearly in n.
This rules out small-height matching of THESE FOUR cross pairs
even if an arbitrary S-unit (not merely one original power) is
used. No claim about all conceivable nonlinear transformations.

This is a stronger obstruction than the previous one moving-base
height test, but NOT an effective upper bound for the recurrence.
The local dominant profiles also explain why the matching
pigeonhole is not automatic: at each of the four finite places
two exponential terms and the unit coefficient n are large;
at the complex place all four exponentials are large. There
are five places and distinct profiles. Need a genuinely different
argument for an effective bound on the actual three-term contact.
Do not add an ineffective theorem as a global axiom.

Added three candidate Lean lemmas to the existing file:
match_phase_mod, match_den_norm_mod, match_cross_cofactors.
Commit 00aedc854afe3f0f6b2f6a02c26e82f32e1e9302,
blob 150c77a80fec55437da8a7e22d409f63b7dd8789.
They prove the exact arithmetic and lower bounds, NOT the
general height inequalities or the published S-unit theorem.
Independent modular computation checked n=4,244,484 mod325;
all phase and norm residues agree. Await strict CI result
before accepting the three new lemmas.
No effective tail cutoff, no global nonvanishing proof found.


## Nonlinear product and complete pair-matching audit

CI 49323929181, job 151774456845: EXPLICIT AXIOM AUDIT
141/141 PASS, standard axioms only. Verified source blob
150c77a80fec55437da8a7e22d409f63b7dd8789.

Reopened the older verified archives in skolem-new-hard-order6:
audits/20261213_lean4_hard6_joint_norm_elimination,
joint_square_elimination, linear_resultant_factors. The nonlinear
product and the two resultant branches have ALREADY been formalized.
Do not duplicate these modules. With A=8+i, B=-4+7i,
P=34*A^n, Q=(4+i)*B^n, R=65^n, at an actual zero
(P+Q)*(P+conj(Q))=A^n*(-34*n-1139*conj(A)^n).
For the previously defined cofactors a and b this gives
5*a*b=N(34*n+1139*conj(A)^n).
Although the right side is a two-term logarithmic-form candidate
with a coefficient of height O(log n), the fixed-prime estimates
on its valuations do not bound either entire cofactor: a,b may have
arbitrary other prime divisors. Their exact 5/13 valuations are
already small (v5=1 and v13=0 for 5ab). No contradiction.

Complete the earlier matching audit: the five terms are
n,P,conj(P),Q,conj(Q). Four cross pairings were handled in the
141-theorem revision. The remaining six have the following
exact residues on n=4 mod48, n=19 mod65 (necessary zero gates):
  P = 12+34i mod65, Q = 11+62i mod65;
  P+conj(P)=24 mod65; Q+conj(Q)=22 mod65;
  N(n+P)=N(n+conj(P))=37 mod65;
  N(n+Q)=N(n+conj(Q))=64 mod65.
Thus all six have norms coprime to65. They remain in the numerator
of the reduced rational norm under any scaling by a Gaussian
S-unit supported over 5,13.

Quantitative height conclusion (ordinary mathematical argument,
not a formalization of Matveev): for the four pairs involving n,
|n+P| >=34*65^(n/2)-n and |n+Q|>=sqrt(17)*65^(n/2)-n.
For the two conjugate pairs apply the complex logarithmic-form
bound, Bugeaud--Evertse Theorem 3.1, p.7, a corollary of Matveev
(https://pub.math.leidenuniv.nl/~evertsejh/16-LinRecBuEv.pdf).
Use (A/conj(A))^n*(-1)-1 and
(B/conj(B))^n*(-(4+i)/(4-i))-1.
The factors have degree <=2; logarithmic heights <=log65 or log17
or 0 and principal argument <=pi. Take both log A_i=5, B=n.
Nonvanishing follows from the residues above. The theorem's
constant is <2*10^15, giving for either conjugate sum T
  log|T| > (n/2)*log65 - 2*10^15*log(2*e*n)
(up to the positive log of the original coefficient magnitude).
For n>=10^20 this exceeds n/2 (use monotonicity of log(2en)/n).
For the other four pairings the previous cofactor lower bounds
also give height >= n/2 after scaling; for the six new pairs
use h(N(z))<=2h(z) and coprimality to65 of the norms.
Therefore EVERY one of the ten pair sums, on the necessary
gates and for n>=10^20, has logarithmic height >= n/2 after
any Gaussian S-unit scaling supported over 5,13. No fixed
sequence of ordinary pair merges using those units can start
by producing a coefficient of logarithmic size in n.
This only concerns these ten pairings and this support, not
arbitrary nonlinear operations or all S-unit methods.

Added two candidate Lean residue theorems
match_shift_norm_mod and match_remaining_pair_residues.
Commit da86053ec87be60ed68d6949e482493c55d8e1ff,
blob 35f830f8baa92910e342550d86e2dfd88ad63d48.
The external height bound is NOT a Lean axiom or a formally
proved theorem. Independent exact modular tests: 100 indices
n=2164+3120*j, j=0..99, all four stated residues PASS.
No new lower cutoff, no effective upper bound.
The complete pair matching audit is finished mathematically;
do not continue trying different pairs. The remaining problem
is a genuinely joint restriction on the three-term local
contact, not rearrangement of the same terms.


## Literature formalization checkpoint: quantitative cutoff and simultaneous systems

CI 49327314499, job 151786588809, EXPLICIT AXIOM AUDIT 143/143
PASS. Only propext, Classical.choice, Quot.sound. Verified source
blob 35f830f8baa92910e342550d86e2dfd88ad63d48.

Reopened original publications (not summaries):
Bugeaud--Evertse, Mathematika 63 (2017), 840--851, Theorem 1.1,
PDF p.3, Theorem 3.1 p.7:
https://pub.math.leidenuniv.nl/~evertsejh/16-LinRecBuEv.pdf
Bajpai--Bennett, Acta Arithmetica 214 (2024), 421--458,
Theorem 6 and section 3, pp.7--9 in arXiv:2308.05162v1:
https://arxiv.org/pdf/2308.05162
Section 3 uses simultaneous linear S-unit equations, full rank
of every m-column restriction, and matching criterion (11)
(N-m-1)*|S| < 2*N. It also explicitly warns that rank can be
lost after matching, so counting alone is not enough.

1. Stronger concrete adapter for the known asymptotic S-part theorem.
With epsilon=3/5 (delta=0), its local conclusion is exactly
  13^(5*v13(a_k)) <= a_k^3
where a_k=N(contactS13(k)), n=2*k.
At a hypothetical zero this contradicts the integer inequality
  (1521*65^n)^3 < 13^(5*n).
The latter starts at n=73 (fails at 72) and holds thereafter,
since 13^5=371293 > 65^3=274625; even n>=74 suffices.
No real-power approximations are needed. On the gate n=4+48*j
the adapter applies for j>=2. A prefix certificate through
4+48*K and this bound for all j>=K, K>=2, together imply global
nonvanishing. The external S-part theorem gives an existential
K, not its effective numerical value. The arithmetic 74 is NOT
an unconditional cutoff for zeros.

2. Apply section 3 to the actual normalized polynomial equation
  F=34XY+(4+i)X+(4-i)Y+34+nZ=0,
X=U^n/conj(U)^n, Y=V^n/conj(V)^n, Z=1/(conj(U)^n*conj(V)^n).
Multiplication by X^a Y^b, 0<=a,b<=d, produces (d+1)^2
rows and (d+2)^2+(d+1)^2 distinct formal monomials (the Z layer
is separate). With five places (one complex, four split-prime
places), criterion (11) fails for every d>=0:
  2*N <= 5*(N-m-1).
This is a finite-dimensional combinatorial obstruction, not
a global impossibility of simultaneous-equation approaches.

More generally, if N>=m+5 and the row space of a proposed lifted
matrix contains a nonzero combination supported on <=5 columns,
then at least m columns are zero for that combination. Choosing
those columns exhibits a nontrivial left-kernel vector, violating
the full-column-rank requirement. This argument is invariant
under invertible row operations. It rules out invoking that
specific rank criterion merely by adding monomial multiples
of the original sparse five-term equation with such a gap.
It does NOT exclude arbitrary nonlinear transformations, nor
all alternative hypotheses of the literature.

Added five candidate Lean statements in commit
f494a6680e48025e94e6ca9f4c22264e1762ec67:
literature_three_fifths_margin,
literature_three_fifths_excludes_zero,
literature_cutoff_closes,
literature_sparse_row_obstruction,
literature_xy_shift_grid_fails.
Source blob 8891c5fb29f82f9d9ba801bd43401db7c743056c.
Strict CI 49329403811 (148 theorems expected), pending.
The full Bugeaud--Evertse and Bajpai--Bennett theorems have not
been formally proved in Lean; the consequences and rank condition
are explicit. No new axiom, no sorry, no global solution claimed.
A fresh check of the announced Alpoge result finds statements
without published proofs; not used as a theorem. Next useful
route must supply additional independent constraints or an
effective bound for the actual norm, not just enlarge a sparse
system by multiplying its existing row.


## Prime / pseudoprime audit and conditional cutoff (2026-12-14)

User asked whether the possible 7-adic zero could be prime or
pseudoprime, and to repair the latest compilation.

CI 49329403811 (job 151794073235) failed on the three-fifths
margin induction and the proof of Gaussian norm nonnegativity.
The sparse-row and XY-grid obstruction theorems independently
reported only standard axioms. Repair commit
30c9fbe68adee0554bbcef6c165897d44e947c11 uses an explicit
monotone multiplication chain and the existing Gaussian
square-nonnegative lemma. CI 49331130339 pending at this note.
The last complete strictly checked baseline remains 143/143.

Interpret the screenshot precisely. In the 7-adic chart
n=4+48*j, alpha is the unique zero in the parameter coordinate j.
The verified theorem hard_mahler_rational_zero_iff proves
that if alpha is rational, then alpha is a natural integer j
and hard(4+48*j)=0. Thus nonintegrality suffices to settle
the original question without an effective upper bound.
Primality, however, is a property of a natural integer, not
of a general 7-adic field element. No assumption of primality
of a putative index or of alpha is permitted.

Uniform arithmetic restrictions:
- hard(n)=0 implies n=4 mod48, hence n is composite and
  cannot be a base-2 Fermat pseudoprime.
- A^64=B^64=1 mod64 and the complete 64-entry modular table
  has only one zero residue, 20. Therefore n=20 mod64.
- Along n=4 mod48, A^n=(8,1) and B^n=(33,56) mod65.
  The original readout gives hard(n)=n+696 mod65, so n=19
  mod65 at any zero.
- Substitution n=4+48*j gives j=3 mod4 and j=45 mod65.
  Hence j=175 mod260, is odd, is divisible by5 and exceeds5.
  In particular j is composite; it cannot even be a prime
  power, because any such power would have base5 and would be
  1 mod4. This last prime-power consequence is mathematical,
  not a separate new Lean declaration.
- For b=2 and b=3 the same j satisfies b^(j-1)=4 mod5.
  Since 5 divides j, b^(j-1) cannot be 1 mod j. This excludes
  Fermat pseudoprimality to both bases at every putative
  integral zero. It does NOT exclude pseudoprimality to all
  other bases, nor exclude such composite integers themselves.
  Mathlib definition reference:
  https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/FermatPsp.html

Independent exact arithmetic replay at the current archived lower
L=r+256*M in ConcreteArchiveNative.lean, blob
fe38994b590880bbbf08d2cfa6cc8bb5b0bfe519, 11370 digits:
L mod3120=2164, L mod64=20. L/4 has distinct prime divisors
1129,52859,57527, each with exponent1; this is partial
factorization only. For m=L/4, using the divisor1129,
2^(m-1) mod1129=293, 3^(m-1) mod1129=600,
5^(m-1) mod1129=621. Thus this particular cofactor is not
a Fermat pseudoprime to bases2,3,5. The corresponding j=(L-4)/48
has divisors5,17,31 (each exponent1); j mod65=45, j mod4=3.
These are tests of the finite lower-bound endpoint, not
identification or exclusion of the unknown root. No new
lower bound inferred from primality tests.
Earlier UPPER_ROUTES.md already excluded prime-power odd
cofactors n/4 at zeros by Frobenius and the 17/48 gates;
the full prime-power reduction there was not all Lean-checked.

The screenshot's 10^5474 lower threshold is outdated:
the exact archive gives no zero below L with 11370 decimal
digits. Its concrete arithmetic premises use native_decide
(compiler-trusted) and independent Python/FLINT replay.
The symbolic certificate uses standard axioms. Any established
inclusive upper bound Nmax strictly less than L would close
the problem; the endpoint L itself is not covered.
Preserve literature_cutoff_closes as an explicit conditional
adapter. Neither Bugeaud--Evertse nor the primality restrictions
supply an effective global cutoff.

Added eight candidate Lean declarations for the prime/modular
audit, including rational7_root_composite_nonpseudoprime, which
applies the restrictions to the actual verified rational-root
bridge. Commits 39b3a23d7436788a47b33f7e46057a03fb649205
and 13d1e4207829ab190838120934577e5e7ec01264, source blob
aacdd8a3028448381184863d9bd1845626e4af33.
CI 49331877716 pending (156 theorem reports expected).
No new axiom or global irrationality theorem claimed.
The prime audit narrows the form of a hypothetical natural
zero, not its existence. Retain the Galois irrationality
route and the conditional effective-cutoff route; a proof
must exclude the remaining composite integer parameters.


## Verified primality checkpoint and Frobenius cofactor descent

CI 49331877716, job 151803002865 completed:
EXPLICIT AXIOM AUDIT 156/156 PASS, only propext, Classical.choice,
Quot.sound. Verified source blob aacdd8a3028448381184863d9bd1845626e4af33.
This includes the actual 7-adic rational-root classification.
The three-fifths repair also passed 148/148 in CI 49331130339.

New direction requested after primality audit: use a prime divisor
of the parameter j itself rather than test whether j is prime.
For j=p*t, p prime and t>=1, n=4+48*p*t, use Frobenius over
an algebraic closure of F_p. If i^2=-1, its Frobenius image is
i or -i, since Frobenius preserves its square. For a Gaussian
integer z, (z mod p)^p is therefore z or conjugate(z).
The same choice applies to both bases A=8+i and B=-4+7i.

Define two ordinary integers
  F_+(t)=4+68 Re(A^4*A^(48t))+2 Re((4+i)*B^4*B^(48t)),
  F_-(t)=4+68 Re(A^4*conj(A)^(48t))
           +2 Re((4+i)*B^4*conj(B)^(48t)).
If u(4+48*p*t)=0 then p divides at least one of F_+,F_-.
This is a descent on the exponent, not an assumed symmetry
of different p-adic roots.

For every t>=1:
- F_+(t)=50 mod65 from the established phase mod65;
- F_-(t)=4 mod65 because A*conj(A)=B*conj(B)=65 and
  each mixed product includes four such factors.
Both reduced integers are therefore NONZERO, independently
of the hypothetical zero assumption.
The norm of either twisted product is 65^(4+48t), so both
coordinates have absolute value <=R=65^(2+24t).
Triangle inequality gives |F_±(t)|<=4+78*R<=82*R.
Thus p<=82*65^(2+24t). In particular
  n<=4+48*t*82*65^(2+24t).
This bounds indices with a bounded prime cofactor, not all
composite parameters. For arbitrary t it grows exponentially
in t, so no effective global bound follows.

Exact independent calculation against the current archived
L (11370 digits) shows the above upper expression at t=261
has 11366 digits and is <L; at t=262 it has 11410 digits.
The expression increases with t. Hence the archived lower
certificate plus this descent excludes every j=p*t with
1<=t<=261. Equivalently every prime divisor p of a hypothetical
integral parameter j must have j/p>=262. This excludes an
infinite family of indices (including j=5*p) without testing
each p individually. The archive's concrete native_decide
premises remain compiler-trusted, as previously documented.
No complete factorization or new all-index lower bound claimed.

Independent modular diagnostic: all 95 primes below500 and
t=1..50, 4750/4750 Frobenius reduction comparisons PASS
(including p=2, with conjugate equal to original modulo2).
400/400 residue checks at t=1..200 for both signs PASS.

Nine new candidate Lean declarations descent_eval_mul through
descent_prime_cofactor_bound. They use the actual pinned
Mathlib Frobenius and AlgebraicClosure APIs; characteristic
transport is charP_of_injective_algebraMap in
Mathlib/Algebra/CharP/Algebra.lean, and the root is supplied by
IsAlgClosed.exists_pow_nat_eq. No independent Frobenius axiom.
Source commit 1cf4cfbb8d6cfbde619314a536bb80cbcdcb8ed4;
API repair ceb80bed666241a06e132e95b72976120285dc22,
blob 84fd1a7ab16a44437709da17da8111739aedf708.
Full CI still required before counting the new declarations
as verified. The calculation t<=261 is independent exact
arithmetic and is not yet a separate integrated Lean theorem.
Do not infer irrationality from these prime-factor restrictions.
The all-composite case and global nonvanishing remain open.


## Iterated Frobenius: prime-power descent and exact 5-factor

CI 49334032201, job 151810757762, failed: the first four descent
lemmas (eval_mul, eval_pow, eval_frobenius, eval_reduced) separately
printed only standard axioms. The remaining errors were explicit
Gaussian coefficient evaluation, distribution of casts in the
characteristic-p field, and definitional unfolding of the readout
(mul_one). Repair commit 20952ee90a65eda8a9a1d276743a2ea03e790f41,
blob 4fba7a5ec3daef777792b03a0d143de1f07cf66d, CI 49335667746.
The last complete verified baseline remains 156/156 until a
successful strict audit of the repairs.

For j=p^e*t, e>=1, the iterated Frobenius in characteristic p
sends i to i or -i. Therefore, exactly as with the single prime,
u(4+48*p^e*t)=0 implies p | F_+(t) or p | F_-(t).
This removes the ENTIRE prime power from the exponent in the
reduced integer; by the earlier nonvanishing and size bounds,
  p <= 82*65^(2+24*t).
Importantly this is a bound on p, NOT p^e. It does not bound e,
so the earlier 261-cofactor exclusion for e=1 cannot be
extended to arbitrary e without another argument. Frobenius
in characteristic p does not preserve congruences modulo p^e.
Explicit counterexample to that congruence upgrade:
p=7, e=2, t=1, n=2356,
u(n)=37 mod49, F_+(1)=16 mod49, both 2 mod7.
This is a counterexample to the congruence upgrade, not a
hypothetical true zero. One also cannot iterate over different
prime factors merely by replacing p with another prime:
the reduced equality has only been obtained in characteristic p.

New exact factor-5 restriction: at a putative zero j is divisible
by 5 from the earlier verified gate. Thus n=4+240*(j/5).
In the Gaussian ring mod25, A^4=A^24=(13,16),
B^4=B^24=(3,21), so the powers at all these indices repeat
their fourth-power residues. The original readout reduces to
  u(4+48*j) = 20+48*j mod25.
Consequently j=10 mod25, i.e. v5(j)=1. Combining the already
verified j=175 mod260 gives j=435 mod1300, and j/5=87 mod260.
In particular the remaining cofactor is odd and coprime to 5,
and is 3 mod4, so it has at least one prime factor 3 mod4 with
odd multiplicity. These last combined CRT and elementary
factorization consequences are ordinary mathematics; no
additional Lean declaration is claimed for them.
The exact factor-5 result is a necessary restriction at a zero,
not an assertion that the 7-adic root is an integer.

Independent modular diagnostic: 95 primes below500, e=1..4,
t=1..50, 19000/19000 comparisons of the iterated descent with
the original modular readout passed. For j=0,5,10,15,20 the
readout modulo25 is 20,10,0,15,5, respectively.

Six new candidate Lean statements:
descent_eval_iterated, descent_eval_primepower,
descent_primepower_divides_reduced, descent_primepower_cofactor_bound,
hard_zero_parameter_mod25, hard_zero_parameter_v5.
Commit b0bdb21b4b9485e0cf21f23d046dc3216738a505,
blob ab882023b5df4882b7c64b11ca4b907d058918dc.
CI 49335833911 pending (171 theorem reports expected).
No global cutoff, no increase of the archived lower bound,
no proof of irrationality. Next genuinely useful step needs
control of the exponent e (not merely p) or a simultaneous
restriction for multiple distinct prime factors. Do not count
the current prime-power reduction as an all-index exclusion.


## Teichmuller correction and effective prime-multiplicity bound

The owner's Gemini quotation distinguishes residue Frobenius and
higher p-adic precision. Correct interpretation (see also FLINT
documentation https://flintlib.org/doc/algorithms/p-adic/frobenius.html
and Mathlib.RingTheory.Teichmuller):
- On the unramified quadratic extension of Q_7 the actual arithmetic
  Frobenius is conjugation, an automorphism at ALL precisions.
  The power map x -> x^7 agrees with it only modulo 7 in general.
- The limit x^(7^(2e)) is the Teichmuller component of a unit, not
  the whole unit and not recovery of the original automorphism.
  The principal-unit component is discarded by this limit.
- At precision 7^k the unit GROUP ORDER is 48*49^(k-1);
  the group EXPONENT is 48*7^(k-1), not its cardinality.
  Individual periods can be smaller.
- Our earlier verified rational-root gate n=100 mod336 implies
  j=2 mod7. Thus 7 itself cannot divide an integral Mahler root.
  We need a prime-power argument at arbitrary possible p, not
  specifically a higher power of 7.

Mathematical effective argument (new in this project; full analytic
and number-field norm formalization is NOT yet in Lean):
Suppose j=p^e*t, e=v_p(j)>=1, p odd, p not in {5,13}, p does
not divide t, n=4+48*j, and u(n)=0. Work in an unramified quadratic
p-adic field containing i, even if p splits. All four characteristic
roots lambda are units there. Write lambda=omega(lambda)*<lambda>,
where omega(lambda)^(p^2-1)=1 and <lambda> in 1+p*O.
Let C be 4 plus the four terms c_lambda*lambda^4*
omega(lambda)^(48*p^e*t). Then
  u(n)=C+48*p^e*t+E,
  v_p(E)>=e+v_p(48*t)+1.
The latter follows by the principal-unit binomial lifting (LTE):
<lambda>^(48*p^e*t)-1 is divisible by p^(e+v_p(48*t)+1).
At a zero, C cannot vanish because the linear term has valuation
exactly e+v_p(48*t), strictly below that of E. Moreover
  v_p(C)=e+v_p(48*t)>=e.
The element C is an algebraic integer in Q(zeta_(p^2-1)); i belongs
to that field for odd p. Every complex conjugate has absolute value
at most 4+(68+2*sqrt(17))*65^2 < 330000.
For D=phi(p^2-1)<=p^2-1, the nonzero rational integer field norm
satisfies
  p^e <= abs(Norm(C)) <= 330000^D < p^(12*D)
because p>=3 and 3^12=531441. To justify the first inequality,
embed all conjugates into the unramified quadratic p-adic field
(all (p^2-1)-th roots of unity are there); their valuations are
nonnegative, and the selected conjugate has valuation >=e.
Hence the unconditional mathematical necessary restriction is
  e < 12*phi(p^2-1) <= 12*(p^2-1).
This bounds e for a given p, and combined with the previous
p<=82*65^(2+24*t) bounds all indices with a bounded prime-power
cofactor t, although the resulting numerical bound is very large.
It does not bound t globally or prove irrationality.

Concrete exact phase certificates instead of assuming the analytic
bound. For p odd, p not in {5,13}, put q=p-1 for split p and
q=p^2-1 for inert p; phase length L=q/gcd(q,48).
Using precision p^8 and iterated p^(16) powers of the unit bases,
enumerated all 8936 phases for 43 primes from 3 to199, excluding
5,13. No unresolved contact at precision p^8. For p=3 account
for v3(48)=1. Every such p has e<=1 if it divides j.
Independently checked the same result directly, using modular
periods of the ORIGINAL recurrence: 17354 phase checks, including
the p and p^2 tables. This bypasses the analytic construction.
24 primes cannot divide j at all:
3,7,11,17,23,29,37,41,47,53,61,71,73,79,89,97,101,109,113,
137,173,181,193,197.
For the remaining 19 primes, p^2 cannot divide j:
19,31,43,59,67,83,103,107,127,131,139,149,151,157,163,167,
179,191,199.
The mandatory p=5 has e=1 by hard_zero_parameter_v5;
13 is excluded by j=45 mod65. This is not a classification of
all prime divisors. These finite exact checks are uniform in
the index because the entire phase period is checked.

Lean repair status:
CI 49335833911 failed on the characteristic-p casts in the two
prime/primepower divisibility proofs. The other new statements
including hard_zero_parameter_mod25 and hard_zero_parameter_v5
printed standard axioms only. CI 49337721547 also failed on casts.
Latest fix uses explicit Int.castRingHom F for the readouts.
Added teich_fast_readout_correct, teich_phase_certificate,
teich_small_prime_exclusions, teich_small_prime_square_exclusions,
teich_norm_exponent_bound, with 43 private phase checks used by
the aggregate declarations. Uses existing FastModCore; added that
dependency to galois-bridge.yml without changing strict audit.
Commits c9109ae50adde6299afeaf90c1a33a551459dbfd (dependency),
7c5ff456e309a6a056baf75e26503a5c75ebb0b3 (certificates),
007c9b30bbcb11468fb0002477c9e5dfe9056678 (cast repair),
source blob 16e90fcbce4c5b62c1e97f6ad0a3587845ce99f5.
The norm adapter only proves the arithmetic implication from
the explicit norm inequalities; the general Teichmuller expansion
and number-field norm construction remain to be formalized.
Latest strict CI must complete before accepting new certificates.
Last full successful baseline is 156/156. No global proof claimed.


## Continuation after context limit: exact smooth-support exclusion

Previous head 6be1f80507f4d105f9d783183cc0f96a63960b12 was verified
on PC D:/DOAM_ENGINE and GitHub research/global-separation.
Strict CI 49339236134, job 151829522606, failed at lines 3870 and
4077: 'change' could not identify integer ring hom applications
of numerals with field numerals. All five teich_* public lemmas,
hard_zero_parameter_mod25 and hard_zero_parameter_v5 separately
printed standard axioms only. Four dependent descent reports had
sorryAx due to those errors. No new complete audit PASS.
Repair 6032bccfa2d72d465da4d0323c02d1d603eeda87 constructs the
field-numeral equality by linear_combination, then uses
simpa [castF] to normalize the ring-hom applications.
No audit rule, theorem hypothesis or conclusion changed.
Lean source SHA256:
04237b424b3912abd7bacdbAA09cf4420faaf7a22e8e84160d5e198ad884944a
Await strict CI on that commit before accepting.

New exact independent calculation, no analytic Teichmuller or
norm hypothesis: teich_smooth_support.py and results JSON.
For each p <= 997 other than 2,5,13, test j=p^k*t. Use modulus
m=p^k (m=3^(k+1) for p=3), step=48*p^k, q=p-1 for split
p and q=p^2-1 for inert p, Lp=q/gcd(q,48).
Both Gaussian bases raised to step*Lp equal 1 modulo m;
m divides step*Lp. Thus u(4+step*t) mod m depends only on
t mod Lp. Verify period separately in the quadratic quotient
rings with X^2-16X+65 and X^2+8X+65 and compare every phase
using the independent scalar recurrences. This proves an
all-index modular necessary condition, not a sampled prefix.

165 primes: 80 excluded entirely, 84 have exponent <=1, and
263 alone has exponent <=2. 1,504,962 phases per method,
3,009,924 total comparisons/readouts across the two methods,
no discrepancy. First 43 primes reproduce the previous
24/19 classification (special modulus 9 for p=3).
At p=263, Lp=1441. Mod 263^2 the sole zero phase is t=1031
for j=263^2*t; at 263^3 there is no zero phase.
These are necessary modular restrictions, not actual zeros.

Using j odd, v5(j)=1, and 13 excluded, any hypothetical j
supported on primes <=997 satisfies
j <= J = 5 * product(p^max_exponent).
The exact J and N=4+48*J are in the JSON; N has 743 bits,
and N < 2^37767 <= archived L. With the archived compiler-
trusted concrete lower certificate (and prior independent
replay), no actual zero can have a 997-smooth parameter.
Therefore a hypothetical zero requires some prime divisor
of j >997. This is a new excluded infinite class, not a global
upper bound, not a proof of irrationality. The exact support
bound has not been formalized in Lean. Keep the prior 156/156
complete baseline until CI passes. Do not count Python as Lean.

Executed locally on the assistant and independently repeated
on owner PC; exact JSON byte identity after LF normalization.
Reproducible command:
  python teich_smooth_support.py --limit 997 --output teich_smooth_support_results.json
SHA256 script: c1a04a045e28274743c43aa54eec5b38a76d70d57198cc678267def8cebd2399
SHA256 JSON: cd28e769447b24d394c9f6059028f3d2293767480ebc495536f6df477a9245be

Next work (in order):
1. Verify complete strict axiom audit on repair 6032bcc; inspect
   actual logs if it fails, do not relax allowed axioms.
2. Formalize the p=263 cube certificate via teich_phase_certificate
   (modulus 18191447, step 873189456, phase length 1441), then
   integrate support bounds using exact certificates; do not
   make a universal smoothness claim from a finite prime table.
3. Seek simultaneous constraints on distinct prime factors
   using their allowed phase classes and the existing index gates;
   exclude more than just smooth supports, ideally all supports.
   Do not simply increase a finite prime limit and call it a proof.
4. Formalize the full local Teichmuller expansion and norm
   divisibility construction. The current norm adapter is conditional
   on explicit norm inequalities. Global irrationality remains open.


## Joint prime-phase propagation: further exact restriction

After the 997 phase-table checkpoint 2a1f17efe2b51562197716327af28bcf2091a0e9,
use the actual index gates j=435 mod1300, j=2 mod7 and j=12 mod17.
For a phase t=r mod Lp at a necessary divisibility p^k|j,
the original parameter lies in j=p^k*r mod (p^k*Lp).
Two residue classes are incompatible iff their difference is
nonzero modulo the gcd of their moduli. Also, a residue
class forcing q^(E_q+1)|j is impossible if E_q is the
already-certified upper exponent. If it forces q^h|j
for a distinct q, at least one surviving q^h phase must
be CRT-compatible. Remove incompatible phases; when every
phase for (p,k) is gone, lower the allowed exponent to k-1.
Inductively an actual zero survives each elimination.
This uses no assumption that all factors are <=997 for
the individual prime exclusions.

Two nonempty rounds: 869 and 2 phase removals, respectively.
38 additional primes are entirely excluded; final classification
among the 165 tested primes: 118 excluded, 46 exponent <=1,
263 exponent <=2. 343 phase classes survive.
The joint necessary conditions further lower the maximum
index of any hypothetical 997-smooth parameter from 743 to
433 bits. Thus no such zero under the prior archived lower
certificate. This is not a bound for unrestricted supports.
For 263^2|j the sole remaining necessary class is
j=71313239 mod99672529. In particular no claim that an actual
zero occurs in that class.

The joint script pins the prior JSON SHA256, records every
discarded phase and its obstruction witness, and stores the
surviving classes and exact product upper bound. Repeated on
owner PC with exact byte-identical result to independent run.
Script SHA256: 92f0afdda65298a8508a2d1b1cc04f234768b72f9f00b9dcd0f3fc6e06012504
JSON SHA256: 8923c4a9e35c66e1ab84c22855f27969e2409fb6493716491f0a1011eb6bb3fb
Run python teich_joint_phase.py after the preceding phase audit.

Lean formalization of this new joint propagation remains open.
First complete the strict audit of 6032bcc (run 49341382431),
then reuse the generic finite phase theorem plus elementary
CRT/divisibility adapters. Next target is a constraint
independent of a fixed prime limit, not mere larger tables.
No global proof or new full Lean PASS claimed.


## Explicit audit ledger and exceptional prime 263

See TEICH_AUDIT.md for definitions, full prime-cap table, exact
conditional upper product, archive trust level, reproducible commands,
SHA256 and explicit verification status. Independent GitHub-data replay
checked 1504962 Gaussian phase readouts and 871 deletion witnesses.
The two candidate Lean declarations teich_no_cube_263 and
teich_263_cube_excluded state the exact cube exclusion, not e263=2.
Their audit is pending. No new complete audit PASS claimed.


## Verified baseline advances to 176/176

CI 49341382431, job 151837306066, source commit
6032bccfa2d72d465da4d0323c02d1d603eeda87, completed success.
EXPLICIT AXIOM AUDIT: 176 / 176 PASS. AXIOM-FREE THEOREMS: 1.
Both descent cast repairs and five teich_* lemmas pass with
only propext, Classical.choice, Quot.sound. No sorryAx.
This supersedes the earlier complete baseline of 156/156.
The two exceptional cube declarations on commit 399fadcb
are in separate CI 49344227820, not yet accepted. No change
to the open global proof obligation or analytic norm gap.


## Publication-ready local obstruction and bit arithmetic

See TEICH_PUBLICATION_NOTE.md. The p=263 square phase maps
1031 to 245 via multiplication by 263 modulo 1441. Exact
bit lengths: j 737 and n 743 initially, j 428 and n 433 jointly.
New Lean candidates teich_initial_bit_budget, teich_joint_bit_budget,
teich_initial_index_bound, teich_joint_index_bound, teich_263_phase_link.
The product index adapters have explicit divisibility hypotheses;
no full formal prime-cap or joint propagation theorem claimed.
Preserve strict CI audit; do not infer global nonvanishing.


## Verified baseline advances to 178/178

CI 49344227820, job 151847520082, source commit
399fadcb3182cfb0acafb54c6bbdc238c4330c68: success.
EXPLICIT AXIOM AUDIT: 178 / 178 PASS.
Both teich_no_cube_263 and teich_263_cube_excluded report only
propext, Classical.choice, Quot.sound. Thus the cube exclusion
is now formally verified, not merely a computational candidate.
The subsequent 183-theorem audit (run 49347165598, source
2d1366f037eb11aed22e537f2714d3720de97778) was still in progress
at the time of this check, in the Galois lemma/axiom step.
Separate DOAM checks 49347165724: both Python and Lean jobs success.
No global proof or full prime-cap formalization claimed.


## Verified baseline advances to 183/183

CI 49347165598 job 151858102178, source 2d1366f, strict
183/183 PASS. All five additional bit-budget/phase-link lemmas pass.

## Global phase-order envelope and smooth-support closure

See GLOBAL_PHASE_ORDER.md. Exact norm computation: 2025 cases,
398 distinct nonzero norms, LCM 36102 bits. Initial and joint
index envelopes 36844 and 36534 bits when all prime divisors
above 997 have phase order <=9. The global norm implication is
mathematical and not yet Lean-formalized. TeichSmoothClosure.lean
and separate teich-smooth.yml are candidates for integrated
smooth-support closure and arithmetic envelope, with explicit
compiler-trusted finite certificates. Pending audit. Original
strict audit unchanged. No global proof claimed.


## Reduced norm envelope and finite ring bridge, order 10

See GLOBAL_PHASE_ORDER10.md. 466 exact norm products cover 2756
exact-order tuples. Independent determinant/resultant/product
checks; 474 extracted primes, 386 large checked, only 5347 and
509689 retain cap 1; unfactored residual retained in full.
U has 36633 bits, initial and joint index envelopes 37376/37066
bits, strictly below 2^37767. Under the archive and mathematical
finite ring argument, any zero requires p>997 dividing j with
joint phase order >=11. Finite ring lifting and cyclotomic
product evaluation replace the infinite Teichmuller limit in
this argument; not yet Lean formalized. Strict baseline 183/183;
integrated smooth-support audit 49356461839 pending.
No global nonvanishing claim. All source, replay and witness
files are saved in the same directory with hashes in the note.


## All-order scalar phase and least-large-prime constraints

See GLOBAL_SCALAR_PHASE.md. For p>997 dividing j, if both
Gaussian phases A^(48j),B^(48j) are scalars modulo p, then
at a zero v_p(j)=v_p(C^(p-1)-1) and
12*j+C^(p-1)-1=0 mod p^(v_p(j)+1), C in {57179,69063}.
Proof uses finite Gaussian ring lifting, not infinite limits.
No bound on p or d is assumed, but scalar hypothesis is essential.
For the least prime divisor p>997, joint period P satisfies
P/gcd(P,J) | d, since gcd(P,j)|J for either certified small cap.
If scalar, norm-one period S divides J. Exact diagnostic: 9424
primes, 2786 scalar local classes, 506 gate-compatible primes,
342 joint class eliminations, 164 remaining scalar primes,
21 least-large candidates in the tested range. No all-prime
or non-scalar exclusion. Mathematical proof and replay saved;
not yet Lean formalized. No global proof claimed.


## All-order Mann torsion nonvanishing and cofactor budget

See GLOBAL_MANN_TORSION.md. New mathematical theorem: the actual
four-phase torsion sum C cannot vanish for ANY roots of unity,
without even XY=ZW. Expand nine terms, take minimal vanishing
subset containing 4, apply squarefree Mann bound to exclude
both X and iX (and other pairs), leaving <=5 terms in mu_30.
All 625 constant-coordinate integer combinations nonzero;
independent degree-eight pair-sum check agrees. Therefore
nonzero norm premise is removed for arbitrary d. Finite ring
lifting gives p^e|Norm(C), hence e<2*phi(lcm(4,d))<=4*phi(d)
for p>997. No uniform bound on d or global nonvanishing.
Separate cofactor budget e*t>=255 for j=p^e*t at a zero;
sparse j=5*p^e requires e odd >=53 and p divides an unfactored
200-digit residual of F_-(5); both rotational axes nonscalar,
scale not +/-1. No sparse closure. Integrated CI 49356461839
failed on missing Decidable instance after 183/183 strict PASS.
Repair 8aa7122, new integrated CI 49362415766 pending.
TeichMannArithmetic.lean: six independent finite arithmetic
checks, separate strict CI candidate. No extra axiom or full
Mann formalization claimed. Exact scripts and hashes saved.


## Generalized angular Fermat quotient and 10000-smooth restriction

Independent Mann arithmetic CI 49364357207 job 151919827929:
6/6 strict PASS. New mathematical all-phase result in
GLOBAL_ANGULAR_FERMAT.md: normalize a=A^48/65^24,b=B^48/65^24;
D is scalar angular torsion sum /4 and Rt is scalar torsion scale.
At a zero e=v_p(j)=v_p(D^(p-1)-1), j=-(D^(p-1)-1)/12
mod p^(e+1). No uniform p-bound; D varies with angular phase.
Exact normalized phase enumeration O(p) table steps instead of
product period, 1061 primes up to 10000, 73247 classes, 13 e=2.
Independent full coverage replay agrees; 135 full-period brute
checks agree. Ascending forced-prime propagation leaves 480 large
primes. All primes <=10000: caps 701/525/3 for e=0/1/2;
cap2 263,3659,5387. Smooth parameter/index products 6320/6325
bits below archive floor. Excludes 10000-smooth parameters
mathematically with exact certificates and archive; not yet Lean.
New arithmetic lemma angular10000_bit_budget pending CI.
No global nonvanishing claim. Integrated 997-smooth CI
49362415766 pending at this checkpoint. Exact code and hashes saved.


## Strict finite angular bridge to the original recurrence

See ANGULAR_BRIDGE_STATUS.md. Strict 8/8 PASS, CI 49368881696
job 151935971006 on be7d33f: original readout, lifted scalar shift,
first-order expansion and hard_angular_fermat. No native_decide.
At a zero, under explicit angular-period and scalar Fermat seeds,
j=r+S*p^e*k, p^e|j, obtain
p^(e+1)|T(r)^(p-1)-4^(p-1)*(1-12*j).
The new original-correction replay checks all 73247 prior classes
across 1061 primes, exact agreement. No new enumeration.
The next three candidate exact-depth/representative theorems
on 93d0c02 have separate strict CI 49369491484 pending.
Mann arithmetic 7/7 PASS, CI 49366097692. Integrated smooth CI
49362415766 failed due to a theorem-local Decidable free variable;
closed instance repair 76423d0, CI 49368966448 pending.
Next formal priority: universal angular/scale seed and Bezout
bridge from verified Frobenius lemmas. Mathematical missing step:
effective separation for actual orbit, not mere finite tables.
No global nonvanishing claim. No relaxed axioms.


## Angular bridge verified 11/11

Strict CI 49369491484, job 151938136768, commit
93d0c024d0bd5977a9b635c3f29b2e3e97b5f138: 11/11 PASS.
All exact-depth and bounded-representative statements verified
with only standard axioms. The last theorem retains the explicit
angular seed, Fermat seed and Bezout witness. Do not equate exact
depth with an upper bound on that depth. Next formal task is to
discharge these premises uniformly for prime p>997 via the
existing Galois/Frobenius lemmas. Global separation remains open.


## Review of order/reciprocity suggestions

See ORDER_SUGGESTION_AUDIT.md. Coprimality gives d|48*p^e*t iff
 d|48*t, not a contradiction. Explicit local witness p=10007,
j=11426053302681203335, u(4+48*j)=0 mod p^2, three gates met,
no forbidden small factors, theta order139, theta^(48*j)=(3992,7851).
Not an actual zero. Candidate kernel certificates and order
cancellation in 8d57fdc, CI 49370969873 pending. All 13 raw e=2
classes in prior range inert; not a universal bound. New exact
quadratic sign identities for h,k,theta in norm-one group H;
S|H/gcd(H,24), strengthened to H/gcd(H,48) when (65|p)=1.
Confirmed across existing 1061 primes; general formalization open.
For m=j/5, Jacobi signs (5|m)=-1,(13|m)=1,(-1|m)=-1.
Zsigmondy gives no link to divisors of j without additional proof.
No global nonvanishing or weakened audit claim.


## Universal angular bridge and concrete closure target

See CONCRETE_CLOSURE_TARGET.md. Strict angular audit 16/16 PASS,
CI 49371381324. New UniversalAngularSeed.lean on 6868105,
CI 49372892863 pending: derive period/Fermat/Bezout hypotheses
for arbitrary prime p>997. No new prime enumeration. The exact
missing contact theorem is v13(norm(contactS13(2+24*j)))<4+48*j
on the surviving tail, by the already verified equivalence
hard_nonzero_iff_discrete_contact13. No global proof claimed.


## Contact13 polynomial exclusion and universal seed repair

See CONTACT13_POLYNOMIAL_AUDIT.md. Existing archived residue
mod 13^2048 independently verified with the actual split13 phase.
LLL and exact Gram determinants, then independent integer dual
certificate T*R=mI and evaluation-column congruences, exclude all
nonzero polynomials degree <=16, coefficients <=2^440. Pure
standard-library replay PASS. No new root digits or prime tables.
Not transcendence or global separation. Universal angular CI
49374581288 failed at scalar nonzero branches after earlier cast
repair; norm seed evaluation and Bezout reported standard axioms.
Repair 8212103 pending strict CI. Integrated finite support
49368966448 final step pending. No new full proof claimed.


## Toric height bridge and accepted universal audits

Universal angular 7/7 strict PASS, CI 49375508317, job 151959599563.
Integrated 997-smooth closure 9/9 compiler-trusted PASS, CI
49368966448 job 151936273845; Galois 183/183 PASS. See
TORIC_HEIGHT_TARGET.md. Both embeddings mod13 exclude every
proper nonempty vanishing subsum at a zero. Six Lean candidates,
CI 49378129425. Actual five-term point satisfies t1*t2=68*t3*t4,
so the log pair is P1 x P1, four ruling lines plus (1,1) graph
G=(x+1)y+x+68. K+D=O(1,1), h=n/2*log65+log68, truncated
contact <=log n. Geometric exceptional curves identified,
not the arbitrary arithmetic cut. Goel Thm6.3 revised Dec14
is a direct match and promises effective constants; no numerical
constant or external theorem formalized here. Both constants
<=2^37750 would suffice against archive. Next task explicit
Vojta encoding/height bound. No claim of global proof.


## Classical toric slope and external dependency risk audit

See TORIC_SLOPE_RISK_AUDIT.md. Goel version Dec14 uses
OpenAI Vojta Theorem A; Alpoege statements-only Dec7 not
accepted. No effective numerical constant for our pair.
Brownawell-Masser on the 5 function-field S-units gives
curve deg(x)+deg(y)<=36*(2g-2+s) off exceptional rulings.
Classical slope candidate 1/72; precise Lean geometry still
open. Conditional arithmetic endgame requires one additive
constant C<=2^37761 including normalization offsets. Then
n/36<=log n+2+C contradicts archive. No actual C obtained.
Finite 10-partition checks PASS. ToricSlopeArithmetic 3
candidate lemmas, CI 49382757847 pending; prior six-lemma
toric-height CI 49378129425 not yet completed. No new axioms,
no global nonvanishing claim. No new prime search.


## Two-orbit bilinear cut escape

See TORIC_BILINEAR_ESCAPE.md. ToricSlopeArithmetic 3/3 strict
PASS, CI 49383169655 job 151987023886; ToricHeightBridge
49378129425 cancelled, rerun requested. Reuse U,V axes:
X=2*(4+i)*U^n, D=conj(U)^n, Y=2*(4-i)*V^n, E=conj(V)^n.
G_h=XY+XE+DY+68DE=2*(u(n)-n) for even n. At zero, Gaussian
elimination of any bilinear cut with B=max coefficient norm
<=2^(n/2), n>=2048 even, gives E*w=-2*n*(aX+cD).
Norm gap 13^n>552*n^2*B*5^n forces zero row; explicit Bezout
of X,D then forces all four cut coefficients zero. Mathematical
proof and exact symbolic/257 even-index replay saved. Candidate
13 Lean lemmas CI 49384172621 pending. No actual cut or Vojta
constant obtained, higher bidegree not covered, no global proof.


## Unconditional two-orbit strip escape

See TORIC_STRIP_ESCAPE.md. Bilinear 13/13 strict PASS, CI
49385299743 job 151994617401; strip 6/6 strict PASS, CI
49385473918 job 151995257206. For any n, polynomial of x-degree
<=1 and arbitrary y-degree, coefficient squared norm B<5^n,
138*B*5^n<13^n, cannot vanish on X/D,Y/E unless zero polynomial.
No hypothesis u(n)=0. Explicit Gaussian Bezout and leading-row
elimination. For n>=32 B<=2^n formally verified; exact arithmetic
shows sufficient n>=19. Exact budgets and 12 power-pair replays
saved. Higher x-degree and actual arithmetic cut unknown. The
old toric-height audit rerun failed on runner shutdown. No
new axioms, no global nonvanishing claim.


## Arbitrary-bidegree toric cut escape via classical Matveev

See TORIC_RESULTANT_ESCAPE.md. At an actual zero of the sequence,
G(x,y) has modulus 2n/65^(n/2). Remove G factors of any nonzero
cut P, substitute y=-(x+68)/(x+1), obtaining nonzero R(x).
Gaussian coprimality excludes R(x_n)=0; the small boundary value
bounds |R(x_n)| above. Classical complex Matveev (BMS Thm9.4)
bounds each algebraic root distance below. Explicit sufficient
budget: deg_x P+deg_y P<=2^100, log max coefficient<=2^100;
then no common zero for even n>=2^1024, below archive. Written
mathematical proof, exact 6 symbolic and integer budget checks.
Four candidate Lean integer lemmas only, da04ac7. The actual
prescribed arithmetic cut and encoded geometry still missing.
Public Matveev Lean source found, uses 4.36.0 not our 4.34.1;
not imported or independently audited. No global proof claimed.


## Concrete toric prescribed-constant input and cut validation

Resultant budget 4/4 strict PASS CI 49387156342 job 152001188319.
See TORIC_VOJTA_CONCRETE_INPUT.md. Actual upstream solver is
proof search over encoded (candidate,stage), not a direct formula.
One A2 patch, Segre [1,x,y,xy], homogeneous cubic contact
z0*z3*(z3+z1+z2+68*z0), epsilon=1/2, C=-1, relative degree 1.
Exact symbolic and 65 readout checks PASS. Intended heights imply
any zero lies in a valid arithmetic cut. Full Problem.Encoded
and actual solver output still missing. Crucial negative control:
four geometric exceptional rulings alone fail at (-2,-2);
66 mandatory integer points in [-8,8]^2, 47 missed by that cut.
Exact decoder checks Q(i) normalization, degree/height budget
and all 66 mandatory points. Bounded separate solver CI prepared;
no actual output claimed. No relaxed axioms, no global proof.


## Rational toric model and fixed-modulus obstruction review

See TORIC_RATIONAL_REVIEW.md. Exact primitive Segre tuple
(ac,bc,ad,bd) from U^n=a+bi,V^n=c+di. At even zero the
homogeneous cubic B=(sum z_i^2)*(38z0-z1+z2-30z3)=-k*65^n.
Alternative base Q, S empty, discriminant zero, epsilon=1/2,
prescribed C=64. Height h/2>n-1/2, contact<=log(65*k), so
valid cut contains every zero n>=256. Rational polynomial
budget 2^97 maps via inverse Mobius to the old 2^100 budget.
Exact checks PASS; nine Lean arithmetic candidates pending CI
49392773959. Rational finite payload not yet upstream typed;
old Q(i) payload typed, CI 49389365892 building solver.
Adapted survey Proposition 53 to actual coefficients: any
modulus m has arbitrarily large modular zeros by ascending
prime lifts; four exact replay examples PASS, full universal
Lean proof not yet done. Fixed modular certificates cannot
close this sequence. No actual cut or global proof.


## Vojta solver continuation, unchanged route

Rational coordinate audit 9/9 strict PASS CI 49394387873.
Original toric Vojta CI 49389365892: payload typed, partial
cache saved, Main interrupted by runner shutdown exit 143
before probe. New workflow uses three bounded 360s build
slices with saved checkpoints; no probe until build succeeds.
Explicit upstream and runtime config axiom audit added;
self-test only, no theorem PASS claimed. See
VOJTA_BUILD_CONTINUATION.md. No actual cut or full Encoded
proof. Continue same prescribed-cut and Matveev route.
