# Baker's explicit abc conjecture closes New Hard (conditional, 2026-12-17)

Scope: New Hard order-6 only,
u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n).
Status: CONDITIONAL mathematical result. Update 2026-12-18: the
implication from an abc bound to the absence of zeros is now
Lean-checked with standard axioms only and WITHOUT the archived lower
bound; see section 8 and baker_conditional/. No new scans; original unchanged.

## 1. Hypothesis

Baker's explicit abc conjecture (A. Baker 2004; stated as Conjecture
1.2 in Laishram-Shorey, Acta Arith. 155 (2012), doi:10.4064/aa155-4-6):
for pairwise coprime positive a+b=c with N=rad(abc)>2, w=omega(N),
  c < (6/5) * N * (log N)^w / w!.
It is open. Known consequences: c<N^1.75 (Laishram-Shorey),
c<N^1.72 and c<(6/5)N^(1+G(N)) with explicit decreasing G
(Chim-Shorey-Sinha, Publ. Math. Debrecen 94 (2019),
doi:10.5486/PMD.2019.8397). The fixed power N^1.72 is NOT enough
here; the full form with (log N)^w/w! is used.

## 2. The zero triple (already in CONDITIONAL_UPPER.md)

Every zero is even (n=4 mod 48). For n=2k>=2048 put a=(2-i)^n,
D=34a+(4-i)conj(a), b=(3+2i)^n. Then u(n)=n+2 Re(Db), so a zero gives
Db=-k+iw with integer w and
  k^2+w^2 = C = 13^n N(D),   841*5^n <= N(D) <= 1521*5^n,
hence |w|<=39*65^k and w!=0. Divide k^2,w^2,C by d=gcd<=k^2 to get a
coprime triple a'+b'=c' with
  c' >= 841*65^n/k^2,
  N  <= rad(k^2 w^2 C) <= 771147*k*65^k*5^n   (771147=13*39*1521).
baker_explicit_abc.py re-checks these identities and bounds exactly
for all even n<=400.

## 3. Computation

Robin: w(N) <= 1.3841 ln N/ln ln N for N>=3. With w!>=(w/e)^w and
(e L/x)^x increasing for x<L=ln N,
  (log N)^w/w! <= (e L/wmax)^wmax,  wmax=1.3841 L/ln L.
Insert the bounds for c' and N (both sides monotone in the
correct direction). Result (mpmath, 60 digits):
- The Baker inequality FAILS for every k >= 2^67.64, i.e. every
  even n >= 2^68.64 (checked on a grid up to k=2^40000; above, the
  margin grows like (ln65-2 ln5)k minus o(ln N)).
- At the archived lower bound k=2^37766 the omega factor is only
  N^0.00057, while N^0.129 would be tolerated.
Hence, assuming Baker's conjecture, any zero satisfies n<2^69.
The archived lower bound excludes every n<2^37767 (and the triple
needs n>=2048, also covered). Therefore:

  Baker's explicit abc conjecture  ==>  u(n) != 0 for all n>=0,

provided the archived lower-bound certificate is correct.

## 4. How much of Baker is actually needed

Much less. It suffices to have, for some eps<0.12924 (the ceiling
2 ln65/(ln65+2 ln5)-1), an explicit abc bound c <= K*N^(1+eps)
with ln K below the margin at the lower bound:
  eps=0.05: ln K < 2.93e11368,  eps=0.10: ln K < 1.08e11368,
  eps=0.12: ln K < 3.41e11367.
So any explicit abc with eps~0.1 and log K of order 10^11367
(about 2^37770) closes the problem. Comparison:
- Unconditional effective abc (Stewart-Yu type) is exponential in
  a power of N: far too weak.
- The external effective ABC used in CONCRETE_ALPOGE_UPPER /
  CONCRETE_DIRECT_ABC has log K of order 2^(2^170) or larger:
  a double exponential, versus the single exponential 2^37770
  required. That is the precise size of the remaining gap on
  this route.

## 5. Caveats for further work on Baker

- A special abc for this one family of triples is not a shortcut:
  k^2+w^2=13^n N(D) is the Gaussian equation W+conj(W)=-2k, i.e.
  the original zero equation. Proving abc only for these triples
  is equivalent to the original problem.
- Two separate trust points: the hypothesis itself and the
  native_decide lower bound. Replacing the latter by a
  standard-axiom certificate would leave only the hypothesis.
- The Gaussian triple of UPPER_TIGHT.md has a better radical ratio
  (0.771 versus 0.886) and would tolerate larger K; not needed for
  Baker's form.

## 6. Next steps

1. Lean: state Baker's conjecture as an explicit hypothesis
   (Prop over coprime triples with Nat radical and omega), prove
   the implication from the triple to n<2^69 using the existing
   ConditionalUpperCore lemmas and an integer form of Robin's bound
   (or replace Robin by a cruder, easily formalized omega bound;
   any bound giving o(ln N) suffices at n>=2^37767).
2. Combine with the lower-bound certificate into one conditional
   theorem `baker_abc -> forall n, hard n != 0`.
3. Survey the status of Baker's conjecture (numerical checks over
   known abc triples, any proven partial explicit forms).

## 7. Why the existing tower route cannot close (added 2026-12-18)

Repo history of the upper bound from external effective abc:
UPPER_TIGHT 2^(2^(3*2^27960000)) -> CONCRETE_ALPOGE_UPPER
134*2^(2^174) -> CONCRETE_DIRECT_ABC 2^E, E~1.17e51~2^170.
In the inspected Alpoge closure (DepthCondition_2) the exponent is
  E(j) = 2^28*j^2*(j+300)*d^2*K,  d=2^(4j-j/11-2)+1,
  K=760*(85d+94)*530,
where j is the least integer with (radical ratio) < 1-1/j.
  j=9 (rational triple, ratio 619/699=0.886): E ~ 2^169.6
  j=5 (Gaussian triple, ratio ~0.771, needs number-field form): ~2^119.9
  j=2 (best conceivable, ratio <1/2):        E ~ 2^81.4
Closure needs E <= 37767 (~2^15.2), or a lower bound of 2^E, i.e.
about 10^24 or more exactly computed candidate digits. Neither a
better triple nor a better j can reach this: the constant structure
of that proof bottoms out near 2^81. Only an abc with constants of
a fundamentally smaller order (Baker-type, section 4) closes the
problem. This is a statement about the size of the published
constants, not about their correctness.

## 8. Lean formalization (added 2026-12-18)

baker_conditional/BakerConditional.lean proves, with standard axioms only,

  AbcTenNinths rad (2^257) -> forall n, hard n != 0,

where AbcTenNinths means c^9 < rad(abc)^10 for coprime a+b=c, c >= 4^(2^257).
The range n < 2^257 is excluded by a kernel computation of the binary
digits (LowerBound257.lean, digit 255 != digit 256), so neither the
archived 2^37767 bound nor native_decide is used. Baker's explicit abc
implies AbcTenNinths(2^257): for such c, log log N >= 177.77 and Robin's
bound give (log N)^w/w! <= N^0.0456 < N^(1/9)/1.2 (baker_conditional/README.md).
That last step is a short paper argument, not formalized.

## Publication

Published: aiXiv:2612.07002, https://aixiv.online/abs/2612.07002 (18 Dec 2026). Public code: https://github.com/Proszeopomoc/skolem-order6-lean/tree/new-hard-baker-conditional
