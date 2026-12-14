# Review of suggested order, reciprocity and primitive-divisor arguments

Same New Hard order-six sequence throughout:
u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n).
At a hypothetical zero n=4+48j. This note audits the six user
screenshots; it does not claim global nonvanishing.

## 1. The proposed contradiction is invalid

If d is the order of theta=B/A=(-5+12i)/13 modulo p, then
d divides H=p-1 for split primes, or p+1 for inert primes,
for p not in {2,5,13}. Thus gcd(d,p)=1 and for j=p^e*t,

    d | 48*j  iff  d | 48*t.

The p-power cannot supply a missing factor of d, but the
cofactor can supply it. Also the zero equation does NOT imply
that theta^(48*j)=1. A weighted sum of phases can vanish
modulo p without equality of the phases.

Exact witness:
    p=10007, j=11426053302681203335,
    n=548450558528697760084, p^2=100140049.
    j=5*10007*2157899*105825719 (all four factors prime).
    j mod p^2=93095121, j mod 1300=435, j mod7=2, j mod17=12.
    u(n) mod p^2=0.
    theta mod p=(5388,3080), exact order=139 (prime).
    theta^(48*j) mod p=(3992,7851) != (1,0).
So even with all three index gates and no forbidden small
prime factors of j, the proposed LOCAL conflict does not occur.
The witness is NOT a natural zero and does not satisfy every
known necessary constraint at all other primes. The archive
excludes this particular finite index as an actual zero.
Local congruences can also recur at arbitrarily large indices;
this is not a counterexample to global nonvanishing.

Five candidate Lean statements added to AngularFermatBridge
in 8d57fdc9a6babee8a053e603de4a19050b89d175:
order_cancel_prime_power, order_audit_readout_correct,
order_suggestion_local_witness, order_suggestion_theta_coordinates,
order_suggestion_trial_division. Use kernel decisions for the
concrete checks, not native_decide. Strict CI 49370969873 pending
at this checkpoint; prior 11/11 remains verified. No relaxed axioms.

## 2. Useful strengthening from quadratic reciprocity

A=UV, B=-U*conj(V), U=2-i, V=3+2i. Let h=U/conj(U),
k=V/conj(V). Both have norm 1 and theta=-1/k.
For odd p not dividing 65, let H=p-(-1|p). H is a multiple of 4.
In the norm-one group (split or inert),

    h^(H/2)=(5|p), k^(H/2)=theta^(H/2)=(13|p).

Proof in the split case: h=U^2/5 and k=V^2/13 in either
component; Fermat and Euler's criterion give the identities.
In the inert case conjugation is Frobenius, U^(p+1)=5,
V^(p+1)=13. E.g. h=U^(1-p), hence h^((p+1)/2)=
U^(-(p^2-1)/2)=(5|p). The sign -1 in theta contributes
nothing because H/2 is even.

The previously used normalized angular generators are
a=A^48/65^24=(h*k)^24 and b=B^48/65^24=(h/k)^24.
Their joint period S obeys S | H/gcd(H,24).
If (65|p)=1, h*k and h/k have order dividing H/2, so the
stronger S | H/gcd(H,48) holds.
If (65|p)=-1, their orders have the full 2-part of H;
the 2-part of S is exactly 2^max(v2(H)-3,0).
This is an exact all-prime refinement of the angular-period
seed, not a prime cutoff. A replay for the existing 1061
large prime rows confirmed the identities and order bounds.
No new broad prime enumeration.

The Legendre symbols (5|p) and (13|p) depend only on p mod 65;
including (-1|p) uses mod 260. They do NOT determine the
full multiplicative order of 65. In particular ord_p(65)
always divides p-1 even when p is inert, since 65 is scalar.
For 65 a square it divides (p-1)/2. This information may
shorten the common scalar-period construction in Lean.

A global necessary parity condition follows from the actual
index gate j mod 1300=435: m=j/5 has m mod260=87 and is
coprime to 260. By quadratic reciprocity for Jacobi symbols,

    (5|m)=-1, (13|m)=1, (-1|m)=-1.

Hence the corresponding weighted products of Legendre signs
over the prime factors of m have these values. This is a
constraint on the entire factorization, not a proof that any
particular large p is forbidden. These all-prime mathematical
facts have not been integrated into the Lean proof yet.

## 3. Other screenshot claims

All three final cap-2 primes <=10000, 263,3659,5387, are inert.
All 13 raw e=2 classes for 997<p<=10000 before CRT also occur
at inert primes. This is a finite observation, not a theorem
excluding every split prime or a proof of geometric tangency.
It follows from exact valuation diagnostics, not from a
derivative or multiplicity calculation.

The 323x reduction is in table-enumeration steps; no 323x
end-to-end Lean speedup has been measured. The large period
is in the ring modulo p, not itself a search of residues
modulo p^2.

Hilbert 90 is relevant to the norm-one parametrization;
the explicit ratios already supply the needed representatives.
Bang--Zsigmondy (positive coprime a>b, exponent >6) yields
a primitive divisor of a^n-b^n, with the corresponding
order equal to n. It does NOT show that this prime divides j
or that a zero of u forces it. The classical theorem for
positive integers is also not automatically a theorem about
Gaussian ratios. No confirmed full Zsigmondy declaration in
our pinned Mathlib; do not assume one.
References:
https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LegendreSymbol/QuadraticReciprocity.html
https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LegendreSymbol/Basic.html
https://mathworld.wolfram.com/ZsigmondyTheorem.html

## 4. Priority

Retain the proven angular Fermat bridge. Discharge its
common scalar seed and Bezout hypotheses for all p>997;
use the sharper order constraints only as proved. The
global separation inequality remains missing. Do not
substitute a false order-versus-index contradiction.
