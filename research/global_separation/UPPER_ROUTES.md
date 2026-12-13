# Upper-bound routes: exact Gaussian norm separation, continued fractions and arithmetic obstructions
2026-12-13. Research branch, not a solution of the hard instance.

Let
u(n)=n+S(n), S(n)=68 Re(A^n)+2 Re(c B^n),
A=8+i, B=-4+7i, c=4+i, U=2-i, V=3+2i.
A=UV, B=-U conjugate(V). All zero indices satisfy n=4 mod 48
and, from the 17 gate, n=2 mod 17. The existing block certificate
excludes all indices below the 5475-digit first candidate.
This work does NOT enlarge that numerical lower bound.

## 1. Why a finite modular sieve alone cannot close this family

The following elementary statement applies to every finite family of
Gaussian roots and coefficients with u(n)=n+2 Re(sum c_j z_j^n).

For any positive integer modulus M there exist arbitrarily large natural
indices n with u(n)=0 mod M.

Proof: Enlarge M to a multiple L_final such that for each odd prime q
dividing L_final, q^2-1 divides L_final. Repeat this requirement for
newly introduced prime divisors. The process terminates, since all prime
divisors of q^2-1 are strictly below the odd prime q. Use the maximum of
required prime-power exponents, not repeated multiplication.

Choose T >= 2 max_{q|L_final} v_q(L_final)+4.
For odd q, modulo q^j, the Gaussian ring is either the unramified
quadratic ring (q=3 mod 4) or the product of two copies of Z/q^j Z
(q=1 mod 4, by lifting the two roots of -1). Every unit component has
period dividing q^(j-1)(q^2-1), and nonunit components vanish after at
most j powers. For q=2 the correction is even, so modulo 2^j it suffices
to work modulo 2^(j-1) on root states. A Gaussian integer of odd norm has
square 1 mod 2, hence power 2^e equals 1 mod 2^e by repeated squaring.
A Gaussian integer of even norm has square divisible by 2, hence its
powers vanish mod 2^e after 2e steps.

Process prime factors in increasing order and their exponents one by
one. At each step m=q^j, the previous period L is a multiple of all
required smaller-prime factors, and v_q(L)=j-1. Thus the orbital
correction repeats along L modulo m on the tail n>=T. For a previous
residue r, choose n0>=T in its class; write u(n0)=q^(j-1)*a mod m,
L=q^(j-1)*b, gcd(b,q)=1. Exactly one digit t mod q makes a+b*t=0 mod q.
The new class r'=n0+tL mod qL retains every previous restriction.
Inductively there is a unique tail zero residue modulo L_final for
u(n) mod L_final; it yields infinitely many modular witnesses for M.
QED (ordinary mathematical proof; the ring decomposition and entire
induction have not yet been formalized in Lean).

Consequently no finite collection of congruences u(n)=0 mod M_i alone
can disprove existence of an integer zero for this family. This does
not invalidate the earlier nonvanishing certificates: their p-adic
valuation obstructions are not finite fixed-modulus exclusions.
upper_routes.py checks the exact state returns and digits for 40
sequences (including zero/nonunit roots and randomized controls) and
17 moduli. 680/680 witness tests and 400/400 exhaustive comparisons over
small complete closure periods passed. These support the proof, not
replace it.

## 2. Exact separation of the homogeneous dominant part

For even n put a=U^n, b=V^n, D=34a+(4-i)conjugate(a).
Then S(n)=2 Re(Db). We have
norm(a)=5^n, norm(b)=13^n and
841 norm(a) <= norm(D) <= 1521 norm(a).
The coordinates of b are coprime: V and its conjugate are
nonassociate Gaussian primes of norm 13. Alternatively, the explicit
integer Bezout induction in UpperRoutesCore.lean proves primitivity
without invoking unique factorization.

If Re(Db)=0 then D is an integer multiple of (b.im,b.re) in
coordinate form, since b is primitive. As D is nonzero this forces
norm(D)>=13^n. But 1521*5^n<13^n for n>=8. Hence S(n) cannot be zero for
even n>=8; the even prefix 0,2,4,6 is checked directly.
This is an actual all-index theorem for the homogeneous cancellation
problem, not for u(n)=0 (which requires S(n)=-n).
Lean verifies dominant_no_cancel, primitivity, norm bound and power gap.

## 3. Continued-fraction necessary condition for full cancellation

Write D=x+iy, b=s+it. A full zero requires
2(xs-yt)=-n. For n>=14, 3042*n^2*5^n<13^n, by direct base case
and induction using (n+1)^2<=2*n^2. Therefore n*|y|<|s| if
|s|>=|t|, or n*|x|<|t| in the opposite case.
In the first case set alpha=t/s and reduced p/q=x/y (q>0);
in the second swap the coordinates. A zero forces the smaller
denominator coordinate to be nonzero, because the larger b coordinate
has absolute value > n/2. Then, with g the gcd of D's coordinates,
Q the positive reduced denominator of alpha,
|alpha-p/q| = n/(2*g*Q*q) < 1/(2*q^2).
Legendre's continued-fraction theorem makes p/q a convergent of alpha.
It cannot be the exact final rational, because n>0.

If a_next is its next partial quotient, the standard lower bound
|alpha-p/q| >= 1/((a_next+2)*q^2) implies

    a_next+2 >= 2*g*Q/(n*q)
             >= sqrt(2)/(39*n)*(13/5)^(n/2).

The proof uses Q>=13^(n/2)/sqrt(2) (primitivity of b) and
q<=39*5^(n/2)/g. This is a new reformulation in our research, not a
claim of historical novelty. An effective upper bound for these
particular partial quotients with exponential rate strictly smaller
than log(13/5)/2 would give an effective zero upper bound. For example,
a_next+2 <= exp(0.4*n) for all n>=N would exclude every zero for
n>=max(N,200); that upper bound is NOT proved here.
Corvaja-Zannier (2005) provide related results for quotients of
power sums with positive integer bases; their hypotheses are not
established for these complex Gaussian rotations:
https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.517/

cf_obstruction.py tests 100 allowed indices 52..4804 with exact
rational continued fractions. None matched a convergent. These are
finite diagnostics, not evidence of an effective global partial
quotient bound. Lean verifies the squared slope threshold and
determinant identity, not Legendre's theorem or the full CF argument.

## 4. Prime-power cofactor obstruction

A zero must have n=4 mod 48, hence n=4m with m odd and m=1 mod 12.
There is no zero at n=4. Suppose m=p^e, p an odd prime, e>=1.
Frobenius in Z[i]/p gives z^(p^e)=z if p=1 mod 4 or e is even,
and conjugate(z) otherwise. Since p|n, u(n)=0 implies p divides
S(4)=228716=4*57179 in the first case, or the reflected correction
243500=4*5^3*487 in the second.
57179 and 487 are primes, both 3 mod 4.
First case: p=57179 and e even. Modulo 17, p=8 and
4*8^e belongs to {1,4,13,16}, incompatible with n=2 mod 17.
Second case: p=487 (5 is split), e odd. Then p^e=7 mod 12,
contradicting m=1 mod 12.
Thus any natural zero would have an odd cofactor m with at least
two distinct odd prime factors.
This is an unconditional arithmetic exclusion of an infinite family,
not an exclusion of all candidates. primepower_obstruction.py verifies
the constants, gate periods, primality, 60 Frobenius identity cases
and the finite residue sets. Lean verifies the last two infinite
modular power cases, assuming the Frobenius/factorization reduction.

## 5. Prime-proximity obstruction

For a zero n>0 (necessarily even), take an odd prime p not dividing
65 and put j=n-p, h=|j|. Then j is odd. Using z^p=z or conjugate(z)
mod p, reduce u(n) to a small integer:
for j>0, F=j+2 Re(sum c z_p z^j);
for j<0, F=j*65^h+2 Re(sum c z_p conjugate(z)^h),
where z_p is z or conjugate(z), and the sum uses coefficients 34,4+i.
The latter expression clears denominators using norm(z)=65.
Both F are odd and hence nonzero. Since p|F, and the sum of doubled
coefficient magnitudes is <77 while |z|<9,
p <= |F| <= (h+693)*65^h.
In particular, at the existing exact 5475-digit lower bound R,
R-3017 > (3017+693)*65^3017. Thus any zero would have NO prime at
distance <=3017 from its index. The test at h=3018 no longer follows
from this particular estimate at R. The necessary prime-free window
grows logarithmically with n. No universal prime-gap theorem is
known that would contradict this logarithmic window. Related
conditional prime-gap arguments are given by Luca, Ouaknine and
Worrell (July 16, 2026): https://arxiv.org/abs/2607.15510.
upper_routes.py verified 656 offset identities for small even n.
The numerical comparison is exact (prime_desert_bound.json).

## 6. Status and reproduction

UpperRoutesCore.lean compiles on Lean 4.35.0, exit 0, all eleven
printed theorem axiom sets contain only propext, Classical.choice
and/or Quot.sound. No sorryAx. The complete modular-witness,
continued-fraction and Frobenius arguments above are not all
reflected in Lean.
Run from this directory with Python 3.12:
python upper_routes.py
python cf_obstruction.py
python primepower_obstruction.py
Reports use exclusive creation; retain/move previous JSON first.
For Lean: lean -o GlobalSeparation.olean GlobalSeparation.lean;
set LEAN_PATH to this directory; lean UpperRoutesCore.lean.
The effective upper bound remains OPEN. Neither the recent
announced effective Subspace Theorem (Alpoge, Dec 7, statements
without published proofs) nor a conditional prime-gap bound has
been used as an established proof. No priority claim. Stable
engine v1.1.0 and public preprint unchanged.
