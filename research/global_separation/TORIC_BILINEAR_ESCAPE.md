# Exact two-orbit escape from bounded bilinear exceptional cuts

Same New Hard order-six sequence throughout. Reuses the two
Gaussian orbital axes already in UpperRoutesCore, HardABCBridge,
OrbitalUpperProbe and PolynomialEscapeCore. No new external
arithmetic theorem, no changed axiom policy, and no global
nonvanishing claim.

## 1. Homogeneous boundary and the original readout

Put U=2-i, V=3+2i, C=4+i, so A=UV and B=-U*conj(V).
For even n=2k set
  X=2*C*U^n, D=conj(U)^n,
  Y=2*conj(C)*V^n, E=conj(V)^n.
The affine torus coordinates are x=X/D, y=Y/E. Exact identities:
  N(X)=68*5^n, N(D)=5^n, N(E)=13^n,
  G_h=XY+XE+DY+68DE=2*(u(n)-n).
Here N(z)=z*conj(z) is the squared complex modulus.
Thus at any actual zero G_h=-2n, a Gaussian integer scalar.
The last equality follows by expanding the four terms
and using even n, not by an approximate angular limit.

## 2. Elimination of bounded bilinear cuts

Suppose a,b,c,d are Gaussian integers, not all zero, and
  P_h=(aX+cD)Y+(bX+dD)E=0.
Let Arow=aX+cD, Brow=bX+dD. Polynomial elimination gives
  E*[Arow*(X+68D)-(X+D)*Brow]
    = Arow*G_h-(X+D)*P_h.
At an actual zero this is -2n*Arow.

Let B=max(N(a),N(b),N(c),N(d)). The ordinary squared norm
triangle bound gives N(Arow)<=2*(68+1)*B*5^n.
If Arow is nonzero, the displayed equation and integrality
give 13^n<=4*n^2*138*B*5^n. For n=2k, k>=1024 and B<=2^k
this is impossible: 2208*k^2<=2^k, by induction or existing
cf_abc_poly, hence the right side is at most 10^(2k),
strictly less than 13^(2k). Therefore Arow=0 and P_h=0
forces Brow=0 since E!=0.

The two exact Gaussian Bezout seeds are
  (1+i)*U-conj(U)=1,
  (4-i)*conj(U)-2*C=1.
By multiplying Bezout identities and taking powers,
X and D are coprime. Arow=0 therefore implies D divides a.
If a!=0, multiplicativity of N gives N(a)>=N(D)=5^n,
which contradicts N(a)<=2^k. Thus a=0, then c=0. The same
argument yields b=d=0. This contradicts nonzero P.

Consequently any nonzero bilinear cut of squared Gaussian
coefficient norm at most 2^(n/2) misses every hypothetical
zero point for n even >=2048. For rational Gaussian
coefficients first clear a common denominator and test the
resulting integral coefficients. This is a sufficient
coefficient budget, not the size of an actual computed cut.

## 3. Scope and geometric warning

This complements the earlier P1 polynomial escape theorem;
it treats (1,1) or smaller bidegree on the new P1 x P1
surface. It does NOT handle all possible exceptional
polynomials of higher bidegree returned by an algorithm.
No explicit arithmetic cut has been extracted. The
prescribed-constant route only closes the sequence if
a valid theorem supplies a cut within an independently
certified avoidance class. No assumption to that effect.

Also the fixed complex circle alone cannot give a positive
uniform angular gap: for |x|^2=68,
  |x+68|^2=68*|x+1|^2,
so y=-(x+68)/(x+1) again lies on |y|^2=68. Thus the
boundary intersects the actual two-radius torus in an
entire real curve; compactness of the torus does not
separate it from the boundary. This does not refute an
effective arithmetic lower bound along the discrete orbit.

## 4. Verification

Previous ToricSlopeArithmetic 3/3 strict PASS:
CI 49383169655 job 151987023886, commit 4cb578b.
Only propext and Quot.sound, no native_decide or sorryAx.
ToricHeightBridge CI 49378129425 was cancelled; rerun
requested, no PASS claimed. New 13-theorem candidate
ToricBilinearEscape.lean on 95dac09, CI 49384172621
pending at this checkpoint. The Python check uses exact
symbolic elimination and independent Gaussian integer
readout/norm comparisons for all 257 even n=0..512.
It does not constitute a Lean proof.

No new prime tables and no new p-adic digits. The arithmetic
Vojta constant remains unknown. Next useful target: either
obtain a certified small cut or extend the explicit avoidance
proof to the actual degree/height of a certified cut.
No external preprint assumed as an axiom.

Reproduce: python verify_toric_bilinear_escape.py
Hashes:
- ToricBilinearEscape.lean: a08f8490600828df973409a76b8523720a6ae544f359512f63db5ce3efb098f1
- verify_toric_bilinear_escape.py: 693d3f46a600f99f6bf57bec62b58ce2369ee09ab5cb1e7da03089fa73b50552
- toric_bilinear_escape_results.json: bb11b93a121d6e80ee9a8199938ae4816128ce22426058da5b3e145fe4a4b23a
