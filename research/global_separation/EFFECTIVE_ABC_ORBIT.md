# EffectiveABC substitution into the orbital model (2026-12-13)

Scope: the hard order-six instance. We use the externally reported and independently
checked OpenAI EffectiveABC theorem, not an assumed numerical value for an unknown
constant. The full integration has not been checked by our own Lean kernel.

Sources:
- https://math.mit.edu/~drew/abc/ (Andrew Sutherland's independent verification,
  OpenAI commit 0a7d702ba75d; ClassicalABC and EffectiveABC passed the listed checks).
- https://github.com/openai/math/blob/main/lean/docs/383.md
The checked log_radical_bound theorem says that for a coprime positive triple
a'+b'=c', 0<eta<1/2, and log(c') >= heightThreshold(eta),
log(rad(a'b'c')) > (1-eta)*log(c').
The constants are wittLength=2^ceil(64000/eta),
digitCount=2^(wittLength^50), heightThreshold=2^(digitCount^3).
The theorem is used exactly as stated, subject to the external verification.

## Orbital substitution
For even n>=8 let a=(2-i)^n, b=(3+2i)^n,
D=34a+(4-i)conj(a), and D*b=x+i*y.
Then u(n)=n+2x, C=x^2+y^2, 841*65^n <= C <=1521*65^n.
The earlier fractional-linear map on unit-circle coordinates X=a/conj(a),
Y=b/conj(b) gives |Y-T(X)|=2|x|/sqrt(C).
A zero requires x=-n/2, hence |Y-T(X)|=n/sqrt(C).

The previous quantitative abc inequality with A>=1, c'^10<=A*rad(a'b'c')^11,
applied to x^2+y^2=C after dividing by gcd(x^2,y^2), yields
 |x|^31 >= [841^10/(A*771147^11)]*(65^(9/2)/5^11)^n.
This uses x,y nonzero; x=0 is excluded by dominant_no_cancel, and y=0
gives distance 2 directly. Consequently the distance has a lower bound
 (2/39)*(841^10/(A*771147^11))^(1/31)
 * exp((lambda - log(65)/2)*n),
 lambda=(4.5*log(65)-11*log(5))/31 >0.
The separation decays strictly more slowly than the required zero distance.
The astronomical interpretation is a phase separation inequality for
discrete rotations; no Keplerian gravitational law is applicable.

## Direct log-radical theorem: explicit upper bound
At a putative zero n=2k>=2048, the preceding norm equation gives
positive k^2,y^2,C, with y nonzero. Divide by their gcd d<=k^2.
Write c'=C/d and R'=rad(a'b'c'). As in CONDITIONAL_UPPER.md,
 c' >=841*65^(2k)/k^2,
 R' <=771147*k*65^k*5^(2k).
For k>=1024 we proved
 771147^10*k^28*(5^20)^k < (65^8)^k.
Multiply and clear denominators: R'^10 < c'^9.
Also c'>4^n, since k^2<=2^n, so log(c')>n.
Taking eta=1/10 in the external log_radical_bound gives a contradiction
whenever n>=H=heightThreshold(1/10): the theorem demands
10 log R'>9 log c'. Therefore every zero has n<H, where
 H=2^(2^(3*2^32000000)).
This is an effective but astronomical upper bound, derived without
enumerating any term at that scale. It is smaller than the direct
substitution of cutoff(delta)^10 into the old log2 A bound, but remains
vastly above the existing 5478-digit lower bound (18198 bits).
No finite search of the remaining interval has been carried out, and
the hard instance is not resolved.

## Checks
effective_abc_orbit.py: exact integer checks for the norm identities
and hypothetical zero inequalities at selected indices, followed by
logarithmic phase diagnostics. No giant tower is constructed.
EffectiveABCOrbitCore.lean: all-index numerical radical-gap lemma
compiled in Lean 4.35.0, exit 0, standard axioms only.
We did not import the 117,320-line EffectiveABC dependency closure;
the external Lean version is 4.34.1. The complete application, including
logarithms, radicals, gcd and bridge to the external theorem, is not
yet formalized end to end. Stable engine and preprint unchanged.
