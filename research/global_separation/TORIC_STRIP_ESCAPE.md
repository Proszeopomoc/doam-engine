# Unconditional two-orbit strip escape

Same original New Hard sequence. This continues TORIC_BILINEAR_ESCAPE
without a new external theorem. No zero hypothesis is needed in the
new result. It is not a proof of nonvanishing of the recurrence.

## 1. Exact denominator argument

For n>=0 let
 X=(8+2i)U^n, D=conj(U)^n,
 Y=(8-2i)V^n, E=conj(V)^n, U=2-i, V=3+2i.
Then x=X/D, y=Y/E, N(X)=68*5^n, N(D)=5^n, N(E)=13^n.
For even n this is the earlier actual toric orbit.

Both pairs X,D and Y,E are Gaussian coprime. The four explicit
Bezout seeds are the two previously verified seeds for U,2*C
against conj(U), and
 (-5+2i)*V+(4+4i)*conj(V)=1,
 -5*(8-2i)+(11+4i)*conj(V)=1.
Multiply Bezout identities and take powers to obtain coprimality.

Consider any polynomial P(x,y)=sum_{r=0}^m (a_r*x+c_r)*y^r
over Gaussian integers, not all coefficients zero.
Let B=max_r(N(a_r),N(c_r)) and assume
 B<5^n and 138*B*5^n<13^n.
Clearing denominators at a zero of P gives
 (a_m*X+c_m*D)*Y^m + E*R=0
for a Gaussian integer R. Coprimality of Y^m,E makes E divide
the leading row L=a_m*X+c_m*D. But
 N(L)<=138*B*5^n<N(E).
Thus L=0. Coprimality of X,D implies D divides a_m, and
N(a_m)<=B<N(D) forces a_m=0, then c_m=0. Remove this row
and repeat; all coefficients are zero, contradiction.

This proof imposes NO bound on m and does NOT assume u(n)=0.
It proves avoidance of every nonzero such polynomial.
The exact sufficient coefficient cap is
 B_max(n)=min(5^n-1, floor((13^n-1)/(138*5^n))).
In particular B<=2^n works for all n>=19 mathematically
by the exact check at n=19 and multiplication by 10<13.
The current formal statement uses the conservative n>=32.
This is a larger coefficient budget than the old conditional
bilinear 2^(n/2) and covers arbitrary y-degree.
Clearing common denominators extends the criterion to
Gaussian rational coefficients if the integral norm cap holds.

## 2. Scope and what remains

The argument is asymmetric: it uses the larger denominator
norm 13^n to dominate coefficient rows growing like 5^n.
For x-degree 2 the crude norm estimate grows like 25^n
and fails, even before coefficient size is considered.
No higher x-degree bound is claimed.
A general effective Vojta cut need not have degree <=1 in x.
No actual arithmetic exceptional cut or arithmetic constant
has been extracted. The original sequence remains unresolved.
The natural next task is to inspect the actual cut, determine
its bidegrees and coefficient heights, and compare them with
these proven avoidance bounds. Do not equate the existence of
a cut with a cut of the required shape.

## 3. Verified results

Bilinear module repaired at commit
298afe5f388243f149283f82ee1ce0a3d8025b00.
CI 49385299743 job 151994617401: 13/13 PASS.
New ToricStripEscape.lean commit
5047fce68c8949def8a6280f9e775bba5ecb3962.
CI 49385473918 job 151995257206: 6/6 PASS.
All printed axioms are propext, Classical.choice, Quot.sound
only; no native_decide or sorryAx. The final theorem
unconditional_strip_escape has no recurrence-zero hypothesis.
The older ToricHeightBridge rerun CI 49378129425 failed after
the runner received a shutdown signal; no mathematical PASS.
The prior ToricSlopeArithmetic 3/3 PASS remains unchanged.

Exact independent Python check: four Bezout seeds, 12
power-pair Bezout replays, eight exact coefficient budgets.
The floor log2 B_max at n=32,64,128,256,1024,2048 is
37,81,169,345,1404,2816 respectively. No prime enumeration.
Run python verify_toric_strip_escape.py to reproduce.

Hashes:
- ToricBilinearEscape.lean: f4e2795bf86b4d3555068a2caf329c9362a74c884cf2b9550903fddb48cb352f
- ToricStripEscape.lean: 5ac8841fc4d149c66f3f1821b207695e25dccaa79d1788862d0e0a3c6cb1e062
- verify_toric_strip_escape.py: 0648c0ff9613703873e60282cf4c32fe5d454649074845709bef33a5bfba5244
- toric_strip_escape_results.json: 1a35c8baa8fb295503c4927ce764fb949a5faa5250144420e2e464a19ccd84ac
