# Four-term ABC bridge for New Hard order 6 (2026-12-15)

Original u(n)=n+34*A^n+34*conj(A)^n+c*B^n+conj(c)*conj(B)^n,
A=8+i,B=-4+7i,c=4+i,U=2-i,V=3+2i. Same sequence, no changes
to baseline, no cloud compute. Work on owner PC DESKTOP-688UDEC.

## Source and verification boundary

Pinned upstream 0a7d702ba75db81ba09de7600adeefcd637588c1.
Read actual source, not a summary:
- lean/ComparatorChallenges/MinimalFourTermException.lean
  blob b1118cfe383910015e46da2f7e1e62d44b1e80dc
- lean/OAI/NumberTheory/Vojta/Unbounded/Four/MinimalException.lean
  blob d9d8bf91ee60cdf503211656b68bcff046c244d1
- Four/Minimality.lean blob 8f133df7c3f18ef86345fdaaec123fad67561098
- HigherAbc/DegreeEstimate.lean blob f1becf9852d3341ecebc311eaa9b9456d3722011
- LinearForms/JetCount/Degree.lean blob 475a36c79dba6f13080553a559350728cac0fce7.

https://math.mit.edu/~drew/abc/ (retrieved 15 Dec): pinned version
passes kernel checks, but both Comparator versions reject an
auxiliary instance proof-term mismatch. Statement comparison
by con-leche and con-ron passes. Do not claim all verification
checks pass. ClassicalABC, EffectiveABC and SharpHigherABC
are independently reported to pass all applicable checks.
The source is not present in the existing local Vojta build
(Unbounded/Four/MinimalException.olean absent). No import of
the external four-term solution into these modules.

The actual minimal_four_term_exception states
(forall c>1, Smallest c) and CanCompute toQbar bad.
Box(c,s) means genus 0 and degree >= c*(r-2), or genus 1
and degree >= c*r, r distinct boundary points.
Smallest.upper gives Estimate c outside exceptional(c):
for every positive u there EXISTS a real constant C,
hgt(coords x)<=c*rad E(coords x)+C*cost u E.
CanCompute computes equations of curves and rational product,
NOT this constant C. The theorem curve_degree_bound is
computable but the supplied generic degree bound is huge.
For c=2 its precision is HigherAbc.prec 3 1=7200.
JetCount.number(3,4,7200)=3^2229958831302657256601811385064483406858481122009888020,
followed by iterated rise in exceptionalDegree. Symbolic
calculation only; do not allocate these naturals.
No useful coefficient-height bound for the actual cut found.

## Four terms and no proper subsum

At a hypothetical zero on n=4+48j:
t1=34*A^n,t2=34*conj(A)^n,t3=c*B^n,t4=conj(c)*conj(B)^n,
W=t1+t4=V^n*C0, C0=34*U^n+(4-i)*conj(U)^n.
Then (n,t2,t3,W) sum to zero. At i=5,-5 mod13, n=6,
their residue tuples are (6,11,9,0),(6,0,0,7).
Of the 16 subset masks, only empty and full vanish in both.
This proves minimality/nonzero for the original tuple once the
explicit phase gate is instantiated. It is an exact finite
residue argument, not an extrapolation from finite indices.

## New height/radical gap (ordinary number-field mathematics)

Use E=Q(i), normalized absolute projective height and radical.
Because the Gaussian integer tuple includes n, the common
ideal factor has norm <= n^2. The archimedean contribution
is at least log(34*65^(n/2)). Thus
 h >= (n/2)*log65-log n.
All primes counted by the radical divide the product n*t2*t3*W.
Apart from primes over 2,5,13,17, only n and C0 can contribute.
The rational prime support of n contributes at most log n;
C0 contributes at most (log N(C0))/2; the fixed support at most
log(2*5*13*17). Existing norm bound N(C0)<=1521*5^n gives
 r <= (n/2)*log5+log n+log(2210*39)
   <= (n/2)*log5+log n+17.
This reduces the asymptotic upper estimate r/h from
2*log5/log65 (~.7711) to log5/log65 (~.3856).
Not a full Lean formalization of hgt/rad definitions yet.

For n>=65536, log65/2-log5 >= 4/13 follows from
log(5/13)<=5/13-1. Also log n<=n/64+63 by log(n/64)<=n/64-1
and log64<=63. Hence h-2r>n/4.
At c=2,u=1, cost(1,Q(i))=2*(1+log2)<4.
At such a point a valid upper estimate forces C>0 and n<16*C.
With the old floor L0=2^37767, C<=2^37763 would suffice
if the actual exceptional curve is excluded. No numerical C.

## Exact transfer to previous toric cut escape

Let x=68*t3/t2, y=68*t4/t2. Because t1*t2=68*t3*t4,
x,y coincide with the earlier toric ratios. Normalize the
new four-tuple by t2. The affine plane coordinates are
 a=t3/t2=x/68, b=W/t2=(x+1)*y/68,
 1+a+b+n/t2=0.
On x+1!=0 the inverse is x=68*a,y=68*b/(68*a+1).
The condition holds at a zero since W!=0.
The previous bilinear/strip/resultant escape can therefore
be reused rather than starting over.

For a nonzero integer polynomial Q(a,b) of total degree d,
P(x,y)=68^d Q(x/68,(x+1)*y/68) is nonzero:
take its largest y-power, whose coefficient is a nonzero
polynomial in x times (x+1)^j. deg_x(P)+deg_y(P)<=2*d.
L1(P)<=68^d*L1(Q) by the binomial theorem.
If d<=2^97 and log max coefficient Q<=2^97, then P fits
the previous 2^100 degree/height budget (log68<5 and
at most (d+1)^2 coefficients). Prior resultant + Matveev
argument excludes such a common zero n>=2^1024.
Clear rational denominators of actual product equation
before testing the budget. This is a conditional mathematical
transfer, not proof that the returned cut meets the budget.
For linear cuts the exact pullback is
68*A+B*x+C*y+C*x*y. Lean source contains that identity.

## Local verification and limitations

FourTermABCCore.lean: finite phase, masks, affine normalization,
inverse and linear pullback. FourTermABCBridge.lean: conditional
real log arithmetic and constant budget. The latter is separated
because initial full-module compilation stalled in library loading.
Both modules now compile cleanly in Lean 4.34.1: 7/7 + 3/3
strict PASS, exit 0. Only standard axioms. The failed chart
inverse compile was repaired by removing a redundant ring tactic.
See four_term_abc_audit.json and the two normalized logs. No assumption of external theorem
or number-field bounds as a global axiom.

No new upper/lower index bound; existing strict 183 baseline
and verified EffectiveABC upper bound preserved. No GitHub
Actions. Next: verify local module, then formalize actual
height/radical interface; find a genuinely small valid exception
and constant or another independent separation. Do not pretend
computability supplies a usable bound.

## Degree-one exceptions (classical geometric argument)

In the four-term projective plane, the four boundary lines are in
general position. An exceptional line meeting U has m=1,g=0;
Box(2,s) requires r<=2. It must meet all four boundary lines,
with at most two at each point, so it passes through two distinct
opposite vertices of the complete quadrilateral. The three possible
lines have equations 1+a=0, 1+b=0, a+b=0. Each forces a proper
vanishing subsum, already ruled out by the two mod13 embeddings.
Thus no degree-one curve in the minimal exceptional locus at c=2
can contain a hypothetical zero. This argument is classical, not
a new Lean proof of the projective geometry. Higher-degree bad
curves are not ruled out merely by this classification.
