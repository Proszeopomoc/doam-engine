# Primary lattice operator without a known prime or phase

2026-12-17. Baseline 4857025. Concrete New Hard only. No new prime interval search, no AI, no CI. Replace large norm/Smith computations by exact congruence arithmetic in a composite modulus. Fixed archived angular charts and scalar orders are still retrospectively obtained from the known p; no independent upper bound on the chart parameters.

## Input and composite modulus

A=8+i, B=-4+7i, CA=126242+68544i, CB=-11884+12737i.
a=A^48/65^24, b=B^48/65^24, R=65^24. Work in Z[i,1/65]. Norm-one a,b have conjugate inverses. Given two kernel vectors (a1,b1),(a2,b2), signed determinant Delta=a1*b2-b1*a2 with S=abs(Delta), and scalar order G, define I_i=abs(Im((A^[a_i] B^[b_i])^24)) using conjugate for negative integers. If I1 and I2 nonzero, let L=gcd(I1,I2), strip all powers of 2,3,5,13, then let L0=gcd(L,R^G-1), strip all prime powers with primes dividing 2*S*G. Construction uses no p; R^G mod L suffices. For every odd p coprime to 65*S*G represented by the two actual angular relations and scalar order, p|L0. Since on a norm-one ratio Im(z)=0 implies z/conj(z)=1 after denominators cleared (the relevant Gaussian raw products have norm a power of 65), the two normalized angular relations hold modulo L0. Their adjugate gives a^S=b^S=1 mod L0. R^G=1 mod L0 by construction.

## Factorization-free simultaneous torsion projection

For any precision h>=1 put M=L0^h, K=L0^(h-1). Every principal unit 1+L0*z in Z[i]/M is killed by K: binomial expansion shows (1+L0^j*z)^L0=1 mod L0^(j+1) for j>=1. Induct. This works for composite L0, not just primes. For d=S or G choose E_d=K*(K^(-1) mod d) (d=1 use E=0). Then E_d=0 mod K, E_d=1 mod d. If x^d=1 mod L0, x^E_d has order dividing d mod M and has the same residue mod L0 as x. Uniqueness follows because the ratio of two such lifts is principal and killed by both coprime d and K. Thus this lifts all prime factors of L0 at once, without factoring L0 or using a prime-dependent Frobenius exponent. For r=j mod S,k=j mod G, define

T_h=4+2*R^(k*E_G)*Re(CA*a^(r*E_S)+CB*b^(r*E_S)) mod L0^h.

Then for actual p|L0 with orders S,G, the image mod p^h is exactly the torsion contact readout. Hence gcd(L0^h,T_h) gives p^e divisibility up to the precision (if v_p(L0)>1, use the actual exponent h*v_p(L0)). At a hypothetical zero, previous bridge identifies the depth e=v_p(j). No implication that a locally compatible phase is an actual zero.

## Division-free primary numerators

Let U1=a^a1*b^b1, U2=a^a2*b^b2, U0=R^G, Ei=Ui-1. Let D=Delta*G. At depth 2 the truncated logarithm is Ei; put W_A=rG*(b2*E1-b1*E2)+k*Delta*E0 and W_B=rG*(-a2*E1+a1*E2)+k*Delta*E0. The adjugate solves the two angular principal-unit corrections, and the factor G solves the radial correction. With V_A=R^k*a^r,V_B=R^k*b^r, the depth-2 numerator is

N2=4D+2 Re(CA*V_A*(D-W_A)+CB*V_B*(D-W_B)).

At depth 3 use Ei'=2Ei-Ei^2 instead in W_A,W_B (twice the truncated log). Then

N3=32D^2+2 Re(CA*V_A*(8D^2-4D*W_A+W_A^2)+CB*V_B*(8D^2-4D*W_B+W_B^2)).

For odd L0 coprime to D, the formulas equal D*T_2 mod L0^2 and 8D^2*T_3 mod L0^3, respectively. All denominators are powers of 65 (unit mod L0), so integer numerator after clearing denominators gives identical gcd. Proof: log multiplication remainder is divisible by L0^3, adjugate removes the 2x2 determinant, and (1+h)*(8D^2-4D*w+w^2)=8D^2 mod L0^3 if h divisible by L0 and w=D*(2h-h^2) mod L0^3. These are exact polynomial identities, not curve fitting.

## Exact diagnostic

228 archived charts, 684 fixed control phases, all 63 archived raw depth-2 contacts (46 selected-compatible); both N2 and N3 recover EXACTLY p^2 in gcd with L0^2 and L0^3 for ALL 63. Naive, uncorrected phase readout gives p^2 in 0/63. All 63 retain exactly p^2 using composite lift at ALL four precisions h=2,3,4,5. Independent prime-specific Frobenius lift compared at p^2 and p^3 for all test phases, and h=2,3,4 for composite control phases. For p263 exhaustively check 11*131=1441 angular/scalar combinations: depth histogram [1437,3,1,0] for depth 0,1,2,>=3. For p263 L=21891331, L0=1841=7*263, gcd2=gcd3=69169; for p101603 all three contacts L0=7823431, gcd2=gcd3=10323169609. Python final result 1.61 seconds on PC (not a benchmark versus a different task). Exact algebraic recovery conditional on given chart and phase, not independent prime prediction.

## Lean

ContactPrimaryLattice.lean: clean LEAN_EXIT=0, 11/11 declarations, 9.77s. Axioms only propext, Quot.sound or none; no sorryAx. Verified log remainder, divisibility, adjugate, division-free inverse, binomial error, one-level and repeated composite principal-unit lift, projection order, preservation and uniqueness. These are algebraic bridge lemmas; complete Gaussian quotient construction, phase/contact identification and all archive computations not end-to-end Lean formalized.

## Phase-free extension (exact replay PASS)

Since actual R generates the order-G scalar subgroup, for each angular r define D_r=(CA*a_torsion^r+conj(CA)*a_torsion^-r+CB*b_torsion^r+conj(CB)*b_torsion^-r)/4. At any represented prime of exact orders S,G, scalar contact of depth >=2 is equivalent to D_r^G=-1 mod p^2; raising by odd G prime to p is injective on the relevant principal units. Thus use gcd with L0^2, extract candidates from gcd residue, verify exact orders and recover unique k from scalar subgroup. No p or known phase in construction. For L0 squarefree at p, p|gcd(g/gcd(g,L0),L0) iff p^2|D_r^G+1 where g=gcd(D_r^G+1,L0^2). For v_p(L0)>1, this extraction only detects depth greater than v_p(L0), not all depth-2 contacts. In the archived chart test this premise is checked afterward. Exact replay on all 228 archived charts: 3,432,124 angular positions, 63 unfiltered angular hits; all 63 reconstruct the archived prime AND phase (including 184 control charts), zero additional contacts. Only 60 distinct small gcd values factored; no giant Smith factors or prime interval scan. Python 21.05s, PY_EXIT=0. In construction extract(l1,l2,S,G) receives neither p nor r; p and archived phases are used only afterward in the verification. Each archived p has v_p(L0)=1, checked afterward. Results exceptional_primes/prime_contact_primary_phasefree.json; reproduce python prime_contact_primary_phasefree.py. All chart inputs remain retrospective; this is not prediction of unknown chart parameters.

## Limitation / next

This removes the large absolute Smith magnitude, prime-specific exponent, and externally supplied phase in the local operator; it does not constrain the set of possible lattice bases or scalar orders G independently of p. No global exclusion of zeros or upper bound on n. Next target is a constraint on chart selection (or independent prime support bound); the operator now allows prescribed charts to be tested without supplying the target prime. Reproduce python prime_contact_primary_lattice.py. Data exceptional_primes/prime_contact_primary_lattice.json.
