# Schanuel review and a self-similar Frobenius descent (2026-12-17)

Scope: New Hard order-6 only,
u(n)=n+S(n), S(n)=2 Re(34 a^n+(4+i) b^n), a=8+i, b=-4+7i,
initial terms 76,499,4134,37393,228720,1799543.
Status: literature review plus an exact algebraic step lemma and a
CONDITIONAL descent. Not a proof of global zero exclusion. Nothing
in this note is Lean-formalized yet. Original search unchanged.

## 1. Was Schanuel used before?

No, never as a hypothesis. It is only discussed in
TORIC_HEIGHT_TARGET.md (section D: p-adic Schanuel excludes an
algebraic irrational 7-adic zero, leaves integer roots) and in
OCO_THREE_ROUTES.md (external review: "Do not treat Schanuel as an
axiom"). UPPER_ROUTES.md section 5 already cites Luca-Ouaknine-
Worrell 2026 for the prime-proximity obstruction.

## 2. What Schanuel-based methods give for this sequence

Bilu, Luca, Nieuwveld, Ouaknine, Purser, Worrell, "Skolem meets
Schanuel", MFCS 2022, doi:10.4230/LIPIcs.MFCS.2022.20:
- p-adic Schanuel is used only to guarantee that the leading
  coefficient a_{j0} of the p-adic interpolation is nonzero, so that
  the zero can be isolated. For New Hard this is already
  UNCONDITIONAL: the linear term makes the interpolation a bijection
  Z_7 -> Z_7 (v_7(F(j)-F(j'))=v_7(j-j'), RATIONAL_TWIST_REDUCTION).
- The zero-free certificate is a modulus m with u_n != 0 mod m
  (Skolem Conjecture / exponential local-global principle). The
  method is stated for SIMPLE LRS. For a sequence with linear term n
  no such modulus need exist even without zeros (u_n=n+1 is zero mod
  every m). New Hard has zeros modulo every power of 2,3,7 (Joint42)
  and a unique p-adic zero at every good prime, consistent with
  DOAM UNKNOWN. This architecture cannot decide New Hard, even
  conditionally.

Bacik, Ouaknine, Purser, Worrell, "On the p-adic Skolem Problem",
STACS 2026, doi:10.4230/LIPIcs.STACS.2026.8:
- Under p-adic Schanuel the algorithm finds rational zeros; whether
  a given p-adic zero is a natural number is stated as open in
  general. For New Hard the nonintegral rational and nonpositive
  cases are already closed unconditionally (GaloisTraceCandidate);
  the remaining case is exactly the open one.

Conclusion: assuming p-adic Schanuel adds nothing beyond what is
already proved here. The missing step is not of Schanuel type.

## 3. Luca-Ouaknine-Worrell mechanism

Luca, Ouaknine, Worrell, "Conjectural Decidability of the Skolem
Problem", arXiv:2607.15510. A zero n=P+m with P a prime close to n
is reduced mod P by Frobenius to an auxiliary LRS w_m. If P is
"good" (does not divide the nonzero norm of w_m) then w_m=0 exactly.
They then count zeros of all auxiliary sequences (Amoroso-Viada)
and need a strengthened Cramer-Granville conjecture for gaps
between good primes; their constant C is not explicit and the
bounds are not implementable. Section 5 of UPPER_ROUTES.md is the
size-only special case (P>|w_m|), which unconditionally gives "no
prime within 3017 of a zero" at the archived lower bound.

## 4. New observation: the auxiliary sequences are New Hard itself

Because a*conj(a)=b*conj(b)=65 (the common norm also used in the
Galois bridge), the Frobenius auxiliary sequences are shifted,
rescaled copies of S. Define for integers c>=0, d, m:
  E(c,d,m) = m + 65^c * S(m+d)
(S at a negative index is an exact element of Z[1/65]).
Original: u(n)=E(0,0,n).

Step lemma. Let P be prime, P not dividing 2*65, and m,d integers.
Then in Z_(P)
  E(c,d,P+m) = E(c,d+1,m)    mod P   if P = 1 mod 4,
  E(c,d,P+m) = E(c+1,d-1,m)  mod P   if P = 3 mod 4.
Proof. Frobenius on Z[i]/(P) is the identity if P splits and complex
conjugation if P is inert. So a^(P+k)=a*a^k, resp. conj(a)*a^k =
65*a^(k-1), and the same for b with the same rule. Coefficients
34, 4+i are unchanged. P+m = m mod P. a,b are units mod P. QED.
In particular (verified exactly):
  P=1 mod 4:  u(P+m) = m + S(m+1)      mod P,
  P=3 mod 4:  u(P+m) = m + 65*S(m-1)   mod P.
The same lemma applied to the exponent only, with m fixed, gives
Z(m,c,P+j) = Z(m,c,j+1) resp. Z(m,c+1,j-1) mod P, where
Z(m,c,k)=m+65^c*S(k).

Consequence: the family {E(c,d,.)} is closed under the LOW step.
Instead of counting zeros of unrelated auxiliary sequences one can
DESCEND inside one explicit family. Reachable pairs from (0,0)
satisfy c>=0, d>=-c, and the number of steps is 2c+d.

## 5. Conditional descent (draft statement)

Call a prime P, P not in {2,5,13}, good for a value v in Z[1/65]
if v=0 or v_P(v)=0.

Hypothesis H(M0,K0).
(i) For every m>=M0 and every reachable (c,d), the window
    [m-floor(m^(1/4)), m] contains a prime P good for
    E(step(c,d,P), m-P).
(ii) For every 0<=m<M0, admissible c and every k>=K0 (K0>2*M0),
    the window [k-floor(k^(1/4)), k] contains a prime P good for
    Z(m,c',k') given by the exponent step.

Claim (to be checked in Lean). Under H(M0,K0), every zero n>=M0 of
u produces, after at most O(log log n) steps, an exact zero of
Z(m,c,k)=m+65^c*S(k) with 0<=m<M0 and k<K0. Each step: the
congruence from the step lemma plus goodness of P forces exact
vanishing at the smaller index; phase 1 reduces m and the exponent
together (m'<=m^(1/4)), phase 2 reduces the exponent with m fixed.
For m>0 and k>=0, 65^c|m bounds c by log_65(M0); m=0 reduces to
S(k)=0. The exact bookkeeping of the finite base set (in particular
negative k and the m=0 branch) is an open obligation of this note.

Difference from LOW: one good prime per level suffices; no
Amoroso-Viada count; the base case is an explicit finite check.
H is a Cramer-type hypothesis of the same nature as LOW Conjecture
4.2 and is NOT proved. Unconditionally only the size argument of
UPPER_ROUTES.md section 5 is available.

## 6. Exact checks (schanuel_low_descent.py)

Exact integer/Fraction arithmetic, Python 3.13, SymPy 1.14 (primality
only). Report schanuel_low_descent_report.json:
- 11772 step congruences (both phases, several (c,d), primes <120
  except 5,13): all hold.
- Base grid c<=8, |d|<=8, 0<=m<1500: no zero of E(c,d,m).
- 3000 random m in [10^6,10^12], random reachable-type (c,d): the
  first admissible prime below m was always good (0 failures).
- Phase 2, 3000 random m<10^4, c<=2, k in [10^6,10^12]: 0 failures,
  again the first prime was always good.
This is evidence for H, not a proof.

## 7. Scope beyond New Hard

The closure property needs all characteristic roots (except the
double root 1) to share one norm, i.e. the four-dominant-roots case
with equal-modulus Gaussian pairs. Then the same family/descent
works with that norm in place of 65. Otherwise the auxiliary
sequences leave the family and the LOW counting is needed.

## 8. Next steps

1. Lean: step lemma for E and Z (pure arithmetic in Z[i]/(P)).
2. Fix the base set exactly and choose explicit M0, K0; run the
   finite base check.
3. State the conditional theorem with H as an explicit hypothesis.
No new scans, no Actions, no claim of a global solution.
