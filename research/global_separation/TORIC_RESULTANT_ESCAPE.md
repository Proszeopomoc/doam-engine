# Explicit arbitrary-bidegree toric cut escape via classical Matveev

Same New Hard order-six sequence. Continue the two-orbit route;
no prime search, no Vojta or Alpoege assertion is used in the
following mathematical implication. This is not a global zero
exclusion without a certified arithmetic cut.

## 1. Quantitative statement

Let P be a nonzero polynomial in Z[i][x,y] with
deg_x P+deg_y P <= L=2^100 and log(max(1, max |P_ij|)) <= L.
Then at any hypothetical zero of u(n) with n even and
n >= 2^1024, the actual orbital point (x_n,y_n) cannot satisfy
P(x_n,y_n)=0. Thus any finite union of such cuts is also avoided
on the entire archived tail (n >= 2^37767). There is no restriction
deg_x<=1 in this result. The bounds on degree and coefficients
are explicit sufficient budgets, NOT measured properties of
an actual output of the Vojta algorithm.

## 2. Remove the boundary factor with a height budget

Use the verified homogeneous identity from ToricBilinearEscape:
G=(x+1)y+x+68 and |G(x_n,y_n)|=2n/65^(n/2) at a zero.
In particular G is nonzero at that point. The polynomial G is
irreducible over Q(i), since its two coefficients x+1,x+68
are coprime. Remove every factor G from P to get Q, still
integral by the primitive polynomial lemma over the Gaussian UFD.
If P vanishes, Q vanishes; if Q is constant this is impossible.

For clarity, write d0=deg_x P, m0=deg_y P. Substitute
x=z, y=z^(d0+1) into the product P=G^a Q. The substitution
is injective on the coefficient boxes of P and its factors,
since their x-degrees are <=d0. Its degree on P is at most
(d0+1)(m0+1)-1 <= (L+1)^2. The Mahler measure M of the
substituted Gaussian polynomial G is >=1 (leading coefficient
is a nonzero Gaussian integer). Multiplicativity and the
coefficient bound |q_j| <= 2^deg(Qsub) M(Qsub) therefore give
log H(Q) <= (L+1)^2 + log H(P) + log(number of terms of P)
            < 2^204.
This uses the elementary bound M(Psub)<=sum |coefficients|.
No factorization search of an actual cut has been performed.

## 3. Eliminate the second orbit

Write d=deg_x Q, m=deg_y Q, d+m<=L, H=max(1,max|Q_ij|),
h=log H<=2^204. Put
  R(x)=(x+1)^m Q(x,-(x+68)/(x+1)).
It is in Z[i][x], has degree <=d+m, and is not the zero
polynomial by the removal of G and the factor theorem over Q(i)(x).
Every coefficient of R is at most H*(L+1)^2*69^L in modulus.
Indeed the coefficient l1 norm of (x+68)^j*(x+1)^(m-j)
is at most 69^m. Hence log H(R) <= h+2 log(L+1)+5L <2^205.

At x=x_n, both |x| and |y_n| are sqrt(68)<9,
and y0=-(x+68)/(x+1) has the same modulus
because |x+68|^2=68|x+1|^2 on that circle.
Also 1<|x+1|<10. At a hypothetical common zero
|y_n-y0|<=2n/65^(n/2). Telescoping the difference of powers
in Q, using Q(x,y_n)=0, yields
 |R(x_n)| <= 2 n H (L+1)^3 100^L / 65^(n/2).
Consequently, if R(x_n)!=0,
 log|R(x_n)| < log n + 2^205 - 2n.

Here R(x_n) cannot vanish for n>=2^1024: write x_n=X/D
using the already verified Gaussian coprimality of X,D.
If R is nonconstant and R(X/D)=0, reducing the homogeneous
equation modulo D shows D divides the leading coefficient.
But N(D)=5^n, and the leading coefficient squared modulus
is less than exp(2^206), impossible. A nonzero constant
R cannot vanish either. This uses exactly the prior
denominator method, now in one variable only.

## 4. Explicit archimedean lower bound

Let rho be any nonzero root of R. The integer polynomial
R times its coefficient-conjugate has degree <=2L and
height <=(L+1)*H(R)^2. Standard Mahler measure estimates
give the absolute logarithmic Weil height
 h(rho) <= log M(R*conj_coeff(R))
         <= 2h+20(L+1) <2^206.
The bound follows from the coefficient l1 estimate and
the primitive minimal polynomial dividing R*conj_coeff(R).
The number field Q(i,rho) has degree Df<=2L.
Put alpha=U/conj(U) and beta=(8+2i)/rho.
Then h(alpha)<=log 5<2, h(beta)<=h(rho)+log 9<2^207.
For a nonzero algebraic number gamma in this field,
|log |gamma|| <= Df*h(gamma), by the height product formula,
so the principal complex log has modulus <=Df*h(gamma)+pi.
Thus one may take modified-height bounds
 A1=2^103, A2=2^310.

Use Matveev in its COMPLEX multiplicative form,
Bugeaud-Mignotte-Siksek, Ann. Math. 163 (2006), Theorem 9.4,
https://arxiv.org/pdf/math/0403046 (p.16 of preprint).
For Lambda=alpha^n*beta-1!=0 the theorem gives
 log|Lambda| > -3*30^6*3^5.5*Df^2*(1+log Df)
                  *(1+log(2n))*A1*A2.
This is the classical published theorem, not a 2026 conjecture.
The explicit integer majorants are:
 3*30^6*3^6<2^42, Df^2<=2^202,
 1+log Df<2^7, A1<=2^103, A2<=2^310,
so the coefficient is <2^670. Nonzero Lambda follows from
R(x_n)!=0. Since x_n-rho=rho*Lambda and
log|rho|>=-Df*h(rho)>-2^307, every nonzero root obeys
 log|x_n-rho| > -2^671*(1+log(2n)).
A zero root contributes log|x_n|>0. The Gaussian leading
coefficient of R has modulus >=1, so multiplying all
root factors (at most L, counted with multiplicity) gives
 log|R(x_n)| > -2^771*(1+log(2n)).
The constant polynomial case satisfies this lower bound too.

Combine with section 3:
 2n < log n + 2^205 + 2^771*(1+log(2n)),
hence n < 2^775*(log n+3).
Take b with 2^b<=n<2^(b+1). For b>=1024,
 2^775*(b+4)<2^b
by elementary induction, starting with 1028<2^249.
As log n<b+1, the inequality is impossible. This proves
the stated mathematical cut avoidance result using the
classical Matveev theorem and standard height facts.

## 5. Formalization and source checks

Previously verified:
ToricBilinearEscape 13/13, CI 49385299743;
ToricStripEscape 6/6, CI 49385473918.
ToricResultantBudget.lean contains four new candidate arithmetic
theorems. They encode integer majorants and the dyadic endgame
ONLY. No formal height estimates or Matveev invocation yet.
verify_toric_resultant_budget.py checks six exact symbolic
examples, including higher bidegrees and removing G factors,
and all displayed integer exponent majorants. All passed.

A public formalization of the classical Matveev theorem was
located at https://github.com/jcobosmeta/lean-matveev-theorem .
Matveev/StatementCheck.lean contains theorem bms, matching
the complex product form above. Source blob
a819967a156a77fa4a9699035c0903706769b792 inspected.
The source toolchain is Lean 4.36.0, unlike our 4.34.1;
no import or migration performed, no independent complete
axiom audit of this external formalization claimed.

The actual prescribed Vojta interface at pinned 0a7d702ba75d,
lean/ComparatorChallenges/EffectiveVojta.lean, gives existence
of a Partrec function Input x Z ->. Cut and a solved predicate.
Its comparator challenge is a statement with sorry (not the
solution). It does not impose these numerical degree/height
budgets on the returned cut. We have not extracted a cut
for our actual encoded surface and have not certified that
encoding. Thus even this much stronger avoidance theorem
cannot yet be used to close the recurrence. Next obligation:
produce and audit the actual cut for the concrete surface,
clear its denominators, and compare its degree and height
with the proven sufficient budgets. No global proof claimed.

Reproduce: python verify_toric_resultant_budget.py
Hashes:
- ToricResultantBudget.lean: 1678a49e515a3a4ca9f74c5f7bf9b1e0c06197a0cec13d17da2acf5bdb3e1f7a
- verify_toric_resultant_budget.py: b6b5fc1f4e3af4ed68737bfe5845aea7a597ebbfc809a9c1e79a419e2e5243b3
- toric_resultant_budget_results.json: 6657ba74a6316efaf55edead9bdde102c9fca650222215ef9355571fb836f855
