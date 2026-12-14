# All-moduli obstruction for the New Hard order-six sequence

Status: elementary symbolic proof below; Lean implementation is a candidate until
the independent workflow passes. This result is not a proof of irrationality or
zero-freeness. It determines a limitation of modular search for this sequence.

Let a=8+i, b=-4+7i and
u(n)=n+68 Re(a^n)+8 Re(b^n)-2 Im(b^n).
These are the original GlobalSeparation.hard terms.

## Claim
For each positive integer m and each natural N, there is n>=N with m|u(n).
In fact if M=(P!)^3, every block of M consecutive indices starting at T>=M
contains exactly one representative for each output residue modulo M.

## Proof
Write C(n)=u(n)-n. Let p be an odd prime. In Z[i]/p, Frobenius squared
fixes every Gaussian integer, since it fixes F_p and i^(p^2)=i. Thus
z^(p^2)=z modulo p, including when z is a nonunit. If x=y mod p^k with
k>=1, the binomial theorem gives x^p=y^p mod p^(k+1). Iterating yields
z^(p^j*p^2)=z^(p^j) mod p^(j+1). Multiplication by additional powers
and telescoping give

  C(n+d)=C(n) mod p^(j+1)
  whenever n>=p^j and p^j*(p^2-1)|d.

For p=2, both a^2 and b^2 are 1 modulo 2. Iterating the same binomial
lift gives a^(2^j)=b^(2^j)=1 modulo 2^j for j>=1. All correction
coefficients are even. Hence C(n+d)=C(n) mod 2^(j+1) if 2^j|d, including
j=0 when evenness suffices.

Fix M=(P!)^3. Suppose n>=M and M|u(n+d)-u(n).
Prove p^k|d for every prime power p^k|M by increasing prime p and,
for that prime, increasing k. The case k=0 is trivial. If p=2, the
previous digit implies the correction congruence at the next power.
If p is odd, every prime divisor of p^2-1 is smaller than p:
write p=2h+1, so p^2-1=(p-1)*2*(h+1). All three positive factors
are at most P and strictly less than p, hence p^2-1 divides M.
The induction on primes gives p^2-1|d; the induction on powers
gives p^(k-1)|d. These two moduli are coprime. Also n>=M>=p^(k-1).
The above correction congruence now holds modulo p^k.
Subtract it from the congruence for u to obtain p^k|d.
Consequently M|d.

For n,n' in [T,T+M) with T>=M, equal output residues imply M|(n'-n)
(after swapping indices if needed). Since the difference has absolute
value <M, the indices coincide. The M outputs therefore permute all
M residues. One output is zero modulo M. For arbitrary m>=1, take
P=m and T=N+M. Then m|M, so this gives the stated arbitrarily large
modular zeros.

## Consequences
No finite choice of moduli, even an arbitrarily large CRT product, can
prove the original sequence zero-free merely by excluding ALL residues
with u(n)=0 modulo that product. For any finite family, apply the
claim to its product. This does not preclude using modular data together
with an independent finite upper bound or a non-modular argument.
It is not a counterexample to the classical Skolem conjecture for
simple recurrences: this sequence is non-simple, with the linear term n.

A proof of irrationality of the unique 7-adic zero remains open.
The previous 121-theorem Galois bridge is unchanged.

Finite exact Python diagnostics: local_global_obstruction.py.
Formal candidate: LocalGlobalObstruction.lean; separate pinned CI.
