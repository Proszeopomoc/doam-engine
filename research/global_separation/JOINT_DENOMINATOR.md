# Joint denominators at a hypothetical zero (2026-12-15)

Original sequence and n=4+48j=2k unchanged. Write
M=5^n,N=13^n,u=U^n,v=V^n, U=2-i,V=3+2i.
P=34uv=x+iy, Q=(4+i)u*conj(v)=z+iw,
W13=P+conj(Q), W5=P+Q, s=x+z=-k at a zero.
Their norms are N*q13 and M*q5 respectively.
Define D=q13/17 and E=q5/17, integral by the exact factorizations
in the old linear resultant audit (also checked as polynomial
identities in JointDenominator.lean).

Read the already checked archive:
D:/SKOLEM_NEW_HARD_ORDER6/audits/
20261213_lean4_hard6_joint_norm_elimination/README.md
20261213_lean4_hard6_linear_resultant_factors/README.md.
At a hypothetical zero the former establishes gcd(n,q5*q13)=1;
the latter establishes gcd(E,13)=gcd(D,5)=1 and both reduced
norms coprime to 67. Therefore gcd(D,67*M*s)=1 and
gcd(E,67*N*s)=1 (as k divides n).
No assumption gcd(D,E)=1 is necessary.

## Exact denominators

From the second-intersection projection formula for each circle
pair, reflected x coordinates are
  X13=s-x+67*M*s/D,
  X5 =s-x+67*N*s/E.
Their reduced positive denominators are EXACTLY D,E, because
the numerators of the fractions are coprime to their denominators.
Reduced_denominator formalizes this: any other integer fraction
representing the coordinate has denominator divisible by D or E.

## Integer linear combinations cannot cancel with small coefficients

Suppose integer A,B produce A*X13+B*X5 in Z, B!=0.
Remove the integral offset (A+B)*(s-x), leaving
  D*E*Z=A*(67*M*s)*E+B*(67*N*s)*D.
Since gcd(E,67*N*s)=1, E divides B*D. Similarly D divides A*E.
The norm bounds give
  17*D <=1521*5^n, 17*E >=841*13^n.
Hence
  841*13^n <= 1521*abs(B)*5^n,
or abs(B) >= (841/1521)*(13/5)^n.
This is a zero-specific exponential cost for integer linear
combination of these particular reflected x coordinates, even
if the two denominators have large common factors. In particular
sum or difference (B=+/-1) cannot be an integer for n>=1 on
this hypothetical-zero gate. It is not a new exclusion of indices:
nothing yet forces such an integer combination at a zero.

JointDenominator.lean checks eight general arithmetic lemmas,
including the exact norm factors, norm inequalities,
denominator divisibility and coefficient bound. Lean 4.34.1,
8/8 strict PASS; standard axioms only. Coprimality from the
original zero is inherited from the earlier separate archive,
not integrated in a new single end-to-end theorem.
No changed initial values, no new upper/lower index bound.
Do not infer that the common denominators are coprime, or that
the reflected points must agree. These two claims are not needed.
No GitHub Actions, no engine work.
