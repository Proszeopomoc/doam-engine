# OCO large-prime cofactor: structural restriction and sparse branch
2026-12-16. Baseline 5d0d002. Original recurrence and gates unchanged.
No new prime interval scan, no new factorization, no Actions. Arithmetic PASS
on owner PC using oco_large_cofactor.py and the three hashed archives in its
JSON report. The mathematical implications depend on the previously archived
necessary caps, Frobenius descent and lower bound n >= 2^37767.

## Uniform cofactor restriction
At a hypothetical zero n=4+48j, let p>997 divide j and write j=p^e*t
with e=v_p(j)>=1. The archived caps imply v5(j)=1 and no prime below 59
except 5 divides j. Thus t=5 or t>=5*59=295.
The earlier lower bound e*t>=255 improves to e*t>=295 using the sparse
branch below. In particular every p>997 with e=1 must have j/p>=295.
This is a relative restriction, NOT a global upper bound on j.

## Sparse branch j=5*p^e
The gates give p^e=29987 mod30940. In particular p^e=3 mod4, so
p=3 mod4 and e odd. Also p^e=9 mod13, and 9 is not a cube modulo 13.
Hence 3 does not divide e, and gcd(e,48)=1. The unit group modulo 30940
has exponent dividing 48 (checked exhaustively). Therefore p must be
target^(e^(-1) mod48) mod30940, one of 11423,15707,28083,29987.
The earlier Frobenius descent for t=5 implies p divides the fixed
nonzero F_-(5). All known large prime factors fail the gate, so p
divides its archived residual R (200 digits, 664 bits). R is not
assumed prime; its base-2 Fermat compositeness witness is replayed.
Since 4+240*R^55 < 2^37767, e<=55 is impossible. e=57 is a multiple of 3.

For e=59 the monotone integer inequality 4+240*p^59 >= 2^37767 gives
an exact p_min (640 bits, recorded in JSON). Write R=p*c. Necessarily
1<=c<=9999254, p=28083 mod30940, c=30603 mod30940. There are exactly
323 such c; exact division checks show none divides R. Thus e=59 is
impossible, without factoring R or searching primes.
Conclusion: e>=61, e odd, 3 does not divide e, with the four residue
classes above. This does not close the sparse case for e>=61.
For t=5 we now have e*t>=305, whereas for t>=295 we have e*t>=295.

## Structural limitation of bounded-prime OCO filters
All 535 distinct archived class and gate moduli checked here have
only prime factors <=10000. More generally let B be a finite cutoff
and let the finite constraints consist of exact valuations for p<=B
and phase congruences whose moduli are B-smooth. Let M be their lcm.
If j0 is ANY member of a nonempty constraint fiber, write j0=s*r,
where s is its B-smooth component and gcd(r,M)=1. By Dirichlet there
are arbitrarily large primes q>B with q=r mod M (for M=1 use ordinary
infinitude of primes). Then j1=s*q has exactly the same valuations
at p<=B and j1=j0 mod M, hence preserves every predicate in that
fiber, including implications conditional on the small valuations.
Thus even imposing that the rough component be a single prime
cannot bound it by finite bounded-prime constraints alone.
This is conditional on a nonempty fiber; it constructs no actual zero
and does not assert that a particular fiber contains a zero. The
previous all-moduli obstruction is related but concerns modular
readouts, not preservation of a fixed smooth component.

## Next
Do not repeat the finite support projection. For t=5,e=61 the
complement space is substantially larger; do not start an uncontrolled
scan. Seek a global relation involving an actual large prime and its
Frobenius cofactor (e.g. coupling distinct large-prime divisors or an
independent norm inequality). Existing exact 13-adic contact remains
the alternate route. No new Lean certification or global upper bound.
