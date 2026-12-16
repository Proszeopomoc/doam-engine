# OCO direct exponent reconstruction — 2026-12-16
Baseline e24f29a. Original New Hard recurrence and archived assumptions unchanged.
No new interval scan, no Actions. Arithmetic and Lean checks on owner PC.

## General noncollapsed cofactor theorem
At a hypothetical zero n=4+48j, write j=5*h*p^e with p>997
a prime, e=v_p(j), and gcd(h,K)=1, where K=M/240 is the archived
37752-bit CRT modulus. The gate v5(j)=1 and excluded prime divisors
2,3,7,13 imply this coprimality. From the archive, p^e=c/h mod K.
No collapse assumption is used. Previous torsion-norm argument gives
0<e<4*p^2. The 2-primary part of K is 2^4092.

For p=1 mod4 take g=p, z=c/h; necessarily z=1 mod4.
For p=3 mod4 the parity of e is determined by z mod4. Replace
g by -p and z by (-1)^e*z. Now g=1 mod4. Write v=v2(g-1)>=2.
If z is not 1 mod2^v there is no solution. Otherwise LTE
(or elementary repeated squaring) yields
v2(g^(2^b)-1)=v+b for every b>=0.
Hence g has order exactly 2^(4092-v) modulo 2^4092, and
generates the subgroup of units congruent to 1 mod2^v.
For p<2^1363, v<=1363, and 4*p^2<2^2728<=2^(4092-v).
Consequently there is at most one possible exponent in the
previous norm bound, without the collapse congruence.
Recover it by successive bits: if a current exponent x matches
z modulo 2^(v+b), then exactly one of x,x+2^b matches at the
next precision; g^(2^b) changes precisely that next bit.
Use k=v+bit_length(4*p^2)<=4091, then verify the recovered e
against the full modulus K and the bound/parity conditions.
This is logarithmically many lifting steps in p bit length, not
an enumeration of exponent values. It still requires a fixed
p AND cofactor h; no upper bound on unknown factors is inferred.
No independence from the existing CRT is claimed.

Five positive constructed controls use the actual c, with h
chosen to yield a prescribed exponent. All pass, including the
1363-bit base / 2727-bit exponent / 4091-bit precision control.
One negative control changes the target by 2^4092 and fails
full CRT after successful 2-adic reconstruction. Controls need
not be primes and are not zeros of the original recurrence.

## Sparse branch
For j=5*p^e and p dividing the archived 664-bit residual N,
the direct digit-lift implementation in oco_sparse_dlog.py
uses p=15 mod32 and v=4. Four synthetic roundtrip checks pass.
The exponent bound gives a unique e across the full allowed
range, eliminating any need to expand the previous 65536 search.
A single FLINT factor_smooth(bits=24,proved=1) returned the same
composite N, no prime factors. This is not a certified trial
division cutoff. Separately Pollard p-1 stage 1, base 2,
B1=1000000, all maximal prime powers <=B1, produced gcd=1
(0.9500294 s on PC). No new factor was discovered.
Do not repeat either run without new information. Sparse branch
remains open; no actual prime divisor of N was tested by the new
direct-log filter. No claim of complete factorization.

## Lean checkpoint increment
OCOExponentBudget.lean: three declarations clean exit 0, standard
axioms propext, Quot.sound only, no native_decide or sorryAx.
odd_flip proves the modular half-step arithmetic; exponent_budget
proves the numerical 1363-bit sufficient threshold; exponent_budget_unique
proves uniqueness from equality modulo the period. The exact LTE
order and complete digit-lift correctness are mathematical arguments
above, not yet integrated Lean theorems. Previous checkpoint unchanged.
Next priority: independent size control for noncollapsed support;
do not confuse fixed-cofactor exponent recovery with global closure.
