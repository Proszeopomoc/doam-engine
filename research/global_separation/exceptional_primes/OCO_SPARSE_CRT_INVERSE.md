# OCO inverse-power CRT and mutual cofactor reconstruction
2026-12-16. Baseline 0ecf1c3. Same New Hard sequence and archive.
No new prime scan, no new factorization, no Actions. Arithmetic PASS on
owner PC. The following implications use the inherited compiler-trusted
ConcreteArchiveNative data/checks and the earlier sparse Frobenius
descent and torsion-norm bound, not a new end-to-end Lean proof.

## Reuse the full archived residue, not just the lower bound
ArchiveBoundCore.archive_class applied to the concrete data/checks
gives n mod M = r at any hypothetical zero, with
M=2^4096*3^2048*5^4096*7^2048*13^4096.
For n=4+240*p^e (j=5*p^e), the exact literals r,M satisfy
240|r-4 and 240|M. Set K=M/240, c=(r-4)/240. Then p^e=c mod K.
The archived integers were read directly from the Lean source;
gcd(c,K)=1 and K has 37752 bits.

Euler's theorem in each prime-power unit group shows that if ell
divides phi(m) and c^(phi(m)/ell) != 1 mod m, then ell cannot divide e.
Exact witnesses for ell=2,3,5,13 were found in the archived moduli.
Thus gcd(e,390)=1. No obstruction to ell=7 was obtained by this test.

## Exact inverse reconstruction
Previous descent and known-factor exclusions imply p divides the
unfactored positive 200-digit residual N (664 bits) in
cofactor_sparse_results.json. Therefore p<=N<2^664.
Since e is odd, the e-th power map on (Z/2^664)^* is bijective;
the exponent of this group is 2^662. Hence p is EXACTLY the least
nonnegative residue (c mod 2^664)^(e^(-1) mod 2^662) mod 2^664.
This removes the unknown prime from the finite exponent test.

Frozen exponent range 1..65536. 49405 fail the Euler obstructions;
16131 inverse candidates computed, 6712 outside 997<p<=N,
9419 fail p|N, zero survive. Independent Python pow comparisons
and power-roundtrip checks every 257 tested candidates. Main loop
4.592 s in the recorded run (hardware dependent).
Consequently e>=65537, gcd(e,390)=1. Earlier lower bound e>=61.
This is only the sparse branch, not an arbitrary rough component.

## All-exponent uniqueness for each possible prime factor
From the exact full CRT target v2(c+1)=4. For odd e,
v2(p^e+1)=v2(p+1), so p=15 mod32. In the 2-adic unit group
modulo 2^4092, -p has exact order 2^4088 by the elementary
valuation identity v2((-p)^(2^k)-1)=4+k. The congruence
(-p)^e=-c mod 2^4092 fixes e modulo 2^4088 uniquely if soluble.
The prior all-order torsion-norm bound gives e<4*phi(d),
d|p^2-1, so e<4*p^2<2^1330 because p<=N<2^664.
Thus each prime divisor of N can correspond to at most ONE exponent
in the entire admissible range, not an infinite sequence of exponents.
A complete verified factorization of N plus discrete logs could
therefore reduce the sparse branch to a short finite list.
No such factorization or full list has been obtained.

## General cofactor coupling (including noncollapsed phases)
At any hypothetical zero write j=s*R, s the <=10000-smooth component.
The established caps and gates give s=5*h with gcd(h,K)=1.
Consequently R=c*h^(-1) mod K. This holds irrespective of the
Frobenius collapse condition. For R=p^e*q^f, gcd(p,K)=gcd(q,K)=1,
so q^f=c*(h*p^e)^(-1) mod K. If gcd(f,lambda(K))=1, exponent
inversion gives the unique residue q mod K; for any odd f,
the same inversion works modulo the 2^4092 factor alone.
This gives an exact two-way arithmetic coupling, but only a
congruence, not an absolute upper bound on q. A large cofactor
may exceed the modulus. No claim of global exclusion or of
independence from the already known CRT archive.

## Next
Do not repeat finite projection or widen the exponent interval
without a reason. The sparse branch now has an all-exponent
uniqueness reduction; factorization of N remains an optional finite
task. For general noncollapsed rough support, seek a size constraint
independent of the archived residue. No new Lean certification or
global upper bound.
