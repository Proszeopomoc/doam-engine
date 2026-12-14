# All-order torsion nonvanishing via Mann's theorem

## Scope and trust boundary

Same original New Hard order-six sequence:
u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n).
At a hypothetical zero n=4+48j, j>0. Write A=8+i, B=-4+7i.
We prove a new characteristic-zero auxiliary theorem for every
torsion phase order, including nonscalar phases. It is not a
proof of nonvanishing of u(n). No general Mann theorem, finite
ring lifting bridge, or global Skolem theorem is assumed as a
Lean axiom. The arithmetic certificates are exact computations.

## 1. Statement

For arbitrary complex roots of unity X,Y,Z,W (no relation
XY=ZW is even needed), put

C=4+(126242+68544i)X+(126242-68544i)Y
    +(-11884+12737i)Z+(-11884-12737i)W.

Then C is nonzero. The same holds for roots of unity in any
algebraically closed characteristic-zero field containing i,
by embedding their finite cyclotomic field into C.

The coefficients are exactly 34*A^4 and (4+i)*B^4 and their
conjugates, not fitted numerical approximations.

## 2. Minimal-relation reduction

Mann, On linear relations between roots of unity, Mathematika 12
(1965), 107-117, DOI 10.1112/S0025579300005210: an irredundant
rational relation of k nonzero terms a_i*zeta_i=0 (summed over i)
has every ratio zeta_i/zeta_j of order dividing the squarefree
product of the primes at most k.

For completeness the standard argument is as follows. Divide
all roots by the first root, and let N be the least common
multiple of their orders. For a prime ell with ell^r exactly
dividing N, write every root as a power of a primitive ell^r
root xi times a root of order dividing N/ell^r. Over
K=Q(zeta_(N/ell)), group the relation by exponent modulo ell.
If r>=2, the relative cyclotomic degree is ell, and the grouped
polynomial of degree <=ell-1 has all coefficients zero.
Irredundancy then forces a single nonempty class; since the
first root is 1, all exponents are divisible by ell, contradicting
the definition of N. Thus r=1. In that case the relative
minimal polynomial of xi is Phi_ell, of degree ell-1. The
grouped polynomial is either zero (same contradiction) or a
nonzero scalar times Phi_ell, so all ell classes occur and
ell<=k. This proves the claimed order bound.

Suppose C=0. Expand it into nine rational-coefficient terms:
4, 126242*X, 68544*iX, 126242*Y, -68544*iY,
-11884*Z, 12737*iZ, -11884*W, -12737*iW.
Choose a minimal vanishing subset containing the first term.
It is irredundant: any proper vanishing subset not containing
the first term can be removed, contradicting minimality.
It cannot contain both X and iX, whose ratio has order 4;
the same argument applies to Y,Z,W. Indeed Mann's bound for
any size is squarefree. The minimal relation consequently has
at most five terms. Applying Mann again, with the first root
equal to 1, all its roots belong to mu_30.

## 3. Exact small coefficient contradiction

Phi_30(x)=x^8+x^7-x^5-x^4-x^3+x+1. In the basis
1,zeta,...,zeta^7 of Q(zeta_30), the coefficients of each
zeta^k for 0<=k<30 are integers in {-1,0,1}. This is
verified by repeated multiplication by x modulo Phi_30
and independently by SymPy polynomial remainder.
In the minimal relation's constant basis coordinate there
must therefore be integers a,b,c,d each in [-2,2] such that

4+126242*a+68544*b+11884*c+12737*d=0.

Each absolute coefficient can occur at most twice. All 625
integer combinations are checked exactly: no equality; the
minimum absolute value is 4. An independent meet-in-the-middle
check in the entire degree-eight basis finds 1801 distinct
pair sums on either side and no matching pair. This
contradiction proves C!=0 for arbitrary root orders.
The finite coordinate argument uses the irreducibility of
Phi_30 in characteristic zero; it is not a claim about
linear independence over a field of characteristic p.

## 4. Consequence for every large prime divisor (nonscalar included)

Let p>997 divide j and e=v_p(j). Let d be the joint order of
A^(48j),B^(48j) modulo p in the Gaussian residue ring, and
m=lcm(4,d). The finite ring evaluation argument of
GLOBAL_PHASE_ORDER10.md works for arbitrary d: in the split
or inert unramified local ring choose primitive torsion lifts
of order m, matching i; lift phases using binomial lifting.
At a hypothetical zero, the torsion sum C vanishes modulo
p^e. More precisely, since the principal units are 1 modulo
p^(e+1), C=-48j modulo p^(e+1), so its local valuation is
exactly e. By the cyclotomic product identity the nonzero
integer absolute norm of C in Q(zeta_m) is divisible by p^e.

Each complex conjugate has absolute value strictly below
4+2*34*65^2+2*5*65^2=329554<330000, since sqrt(17)<5.
Hence

p^e <= |Norm(C)| < 330000^phi(m).

Since p>997 implies p^2>330000, it follows that

e < 2*phi(lcm(4,d)) <= 4*phi(d).

For p>330000 the same proof yields e<phi(lcm(4,d)).
This removes the previous nonzero norm assumption for
unrestricted phase orders. The argument does not bound d
and does not exclude small positive valuations such as e=1.
Tate--Voloch, Linear forms in p-adic roots of unity (1996),
Theorems 1-2, gives separation for a fixed p; it supplies no
uniform numerical bound across the variable primes here.
Source https://www.math.canterbury.ac.nz/~f.voloch/Pdfs/root10.pdf.
Do not infer a uniform p-adic gap from Mann's exact equality
result.

## 5. Separate concrete cofactor restriction

The previously verified descent_primepower_cofactor_bound
gives p<=82*65^(2+24*t) at a zero with j=p^e*t, e>=1.
For p>997, t is divisible by 5 by the established index gate.
If e*t<=250 then t>=5, e<=50, t<=250.
Use 82*65^2<2^19 and 65^24<2^145:
p^e<2^(19e+145et)<=2^37200.
Therefore n=4+48*t*p^e<2^37214<2^37767, contradicting the
archived lower bound. Thus every such decomposition has
e*t>=255 (e*t is a multiple of 5). This works for nonscalar
and scalar phases, not only a fixed set of primes. The archive
uses explicitly named native_decide certificates.

For the special sparse case j=5*p^e, p>997, the gate j=3 mod4
forces p=3 mod4 and e odd. Frobenius then reflects the bases
and p divides the fixed nonzero F_-(5) of 223 decimal digits.
Two exact recurrences independently agree on F_-(5).
The archived bound rules out e<=51 because
4+240*|F_-(5)|^51<2^37767. Thus e>=53.
Using the three index gates, p^e must equal 29987 mod30940.
Four extracted large prime factors 2927,835643,1013603,1127461
are entirely excluded by their exact power cycles mod30940.
A 200-digit residual remains unfactored; base 2 is an explicit
Fermat compositeness witness. A bounded ECM attempt (B1=5000,
B2=50000,12 curves) did not factor it. No assumption on its
prime divisors or their residue classes is made.

Writing U=2-i,V=3+2i gives A=UV,B=-U*conj(V).
The exact gcds of F_-(5) with Im(U^240), Im(V^240),
65^120-1 and 65^120+1 are 48,48,48,2 respectively.
Thus in this sparse case neither rotational axis can become
scalar mod p and the common scale R=65^(24j) cannot equal
+1 or -1 mod p. This is a genuine all-p restriction within
the fixed-cofactor branch, not its elimination.
No extrapolation of these gcd identities to arbitrary t.

## 6. Audit and reproducibility

Strict Galois audit 49356461839 repeated 183/183 PASS.
Its integrated finite-support module failed only at the
Decidable synthesis for the universal PhaseData proposition
(line 57); dependent sorryAx reports resulted. Source repair
8aa71223e7985b2786fa614df14e02435a80c3d2 supplies explicit
local decidability. New integrated audit 49362415766 pending.
No modification of the permitted axiom set or trust boundary.

TeichMannArithmetic.lean and mann-arithmetic.yml separately
check the six concrete arithmetic certificates with pinned
Lean and standard axioms only. No Mathlib build is needed for
this independent finite audit. They do NOT prove Mann's
theorem or the full algebraic implication. Pending CI.

Reproduce from research/global_separation:
    python mann_torsion_certificate.py
    python cofactor_sparse_certificate.py

Hashes:
- mann_torsion_certificate.py: 13fc1123aecac640eb848fc5a20a93776c0043d0185539a77fde53c02afde99c
- mann_torsion_results.json: f8f2de540e51c025a0509703aa3178844e64528c9b998ae385d85f11ada132bb
- cofactor_sparse_certificate.py: 782c0be26c0250b769614ab839b311999abfc858436c5680498e98e8d6052639
- cofactor_sparse_results.json: 7781e3937488c0b33dbf4bc361ca15b829bdb78d5db8734c647667ba5570ae65
- TeichMannArithmetic.lean: 728e0ff4fdefc7e716e9749fd9e765f224bdd5bac974f981478af55f30557b81

Next priority: use the all-order nonzero torsion result to
seek an effective small valuation bound for the actual
phase orbit, not all independent torsion configurations,
then combine it with the cofactor budget and existing
archived lower threshold. Formalize the finite ring and
Mann reduction separately. No global proof claimed.
