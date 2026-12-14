# All-order scalar phase obstruction and least-large-prime constraint

## Scope

The sequence is unchanged:
u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n).
At a hypothetical zero write n=4+48j, j>0. Let p>997 divide j,
and e=v_p(j)>=1. Put A=8+i, B=-4+7i, and R=65^(24j).
The following is a mathematical argument and exact computational
diagnostic, not yet a Lean-verified theorem and not a solution of
global nonvanishing. The scalar hypothesis is essential.

## A. Exact Fermat-quotient obstruction at arbitrary prime and order

Assume both A^(48j) and B^(48j) are rational scalars in Z[i]/p.
This means their imaginary coordinates vanish, even in the split
case; it does not merely mean that each component lies in F_p.
Their common Gaussian norm is R^2. Consequently the two scalar
phases are epsilon_A R and epsilon_B R, with epsilon_A,epsilon_B
in {+1,-1} (as residues modulo p).

These identities lift to modulus p^(e+1). For example,
A^(48j)/R = ((A^2/65)^(24j/p^e))^(p^e).
The denominator is a unit. Frobenius is bijective modulo p on
the Gaussian residue ring (a field or a product of two fields),
and fixes the two signs. Thus the inner unit has residue epsilon_A.
Repeated binomial lifting shows that its p^e-th power equals
epsilon_A modulo p^(e+1). The argument for B is identical.

The exact fourth-power coefficients are:
34*A^4 = 126242+68544i,
(4+i)*B^4 = -11884+12737i.
Substituting the lifted scalar phases gives
u(4+48j) = 4+48j+4*C*R mod p^(e+1),
where C=63121*epsilon_A-5942*epsilon_B belongs to
{57179,-57179,69063,-69063}.

If u=0, then CR=-1-12j mod p^(e+1). In particular C is a unit.
Since p^e divides j, Fermat and binomial lifting give
R^(p-1)=1 mod p^(e+1).
Raising the congruence for CR to power p-1 and using e>=1 yields
C^(p-1) = (1+12j)^(p-1) = 1-12j mod p^(e+1).
The equality discards all terms of degree >=2 in j, since
2e>=e+1. As p>997 is coprime to 12, the right-hand correction
has valuation exactly e. Therefore at a hypothetical zero:

    v_p(j) = v_p(|C|^(p-1)-1),
    12j + |C|^(p-1)-1 = 0 mod p^(e+1),
    |C| is either 57179 or 69063.

These hold with no upper bound on p or the joint phase order d.
In particular a scalar-phase divisor with e>=2 must be a
Wieferich prime for one of these two fixed bases. If it is not
Wieferich for either base then necessarily e=1 in this branch.
The exact cofactor digit j/p^e modulo p is also determined.
No general assertion about the occurrence of Wieferich primes
or the non-scalar phase branch is made.

If p is inert and d divides p-1, both phases are scalars
automatically, because F_p^* is the unique subgroup of order
p-1 in F_(p^2)^*. If d is also odd, R has odd order
(in the inert case p-1 has 2-adic valuation 1 and 24j is even);
the signs must both be +1 and C=57179. For split primes,
d dividing p-1 does NOT imply scalar phases; the two components
can differ.

## B. A constraint on the least prime divisor above 997

Let P be the joint order of A^48 and B^48 modulo p. It divides
p-1 (split) or p^2-1 (inert). All prime divisors of P are strictly
smaller than p: in particular p+1 is even and its odd prime factors
are at most (p+1)/2. Let J denote either of the already certified
finite small-prime products, with the relevant necessary caps.
If p is the LEAST prime divisor of j above 997, then gcd(P,j)|J.
The phase order is d=P/gcd(P,j), so

    P/gcd(P,J) divides d.

This holds for scalar AND non-scalar phases. It forces the part
of P not absorbed by the available smaller prime powers to remain
in d. It is an order-divisibility condition, not an upper bound.

For scalar phases define S as the LCM of the orders modulo p
of (A/conj(A))^48 and (B/conj(B))^48. The norm-one group has
order p-1 in the split case and p+1 in the inert case. Therefore
S divides p-1 or p+1, and scalar phases are equivalent to S|j.
If p is the least prime divisor above 997 and the phases are
scalar, then S|J. This can rule out a scalar branch whenever S
forces a forbidden smaller prime power. It is not a bound for
the non-scalar branch.

## C. Exact diagnostic (not a global prime cutoff)

For every prime 997<p<=100000, determine S from exact orders
with checked factorizations. For j=S*t, the signs depend only
on the parity of t, and R=(65^(24*S))^t. Solve the resulting
scalar phase congruence in F_p by a checked baby-step/giant-step
discrete logarithm for each parity. This enumerates all scalar
phase classes, not sampled indices. For each class determine
e from the exact valuation of C^(p-1)-1 and construct the
required residue j mod p^(e+1) by CRT. Verify Gaussian powers,
the original readout, and an independent scalar recurrence.
A further shift in the last p-adic digit is checked nonzero.
Apply the existing gates j=435 mod1300, j=2 mod7 and j=12 mod17.
Then propagate necessary smaller-prime caps and phase classes.

Results:
- 9424 primes checked, 2786 local scalar classes.
- All of those scalar classes have e=1 in the tested range.
- 506 primes retain a scalar class compatible with the index gates.
- Joint propagation rejects 342 classes: 338 forbidden powers,
  4 incompatible forced smaller-prime phases.
- 164 primes retain a scalar class, and 21 can additionally be
  the least large prime divisor within this tested range.
- The least-large list is 1283,2539,4007,5743,7079,7823,8627,
  13619,21767,22727,25183,27239,27407,27487,37879,39119,
  45959,47903,58699,65839,74279.

The script replays each computed class and stores each joint
elimination witness. The same arithmetic implementation is used
for replay; independent Gaussian/scalar readout comparisons occur
within the checks. The finite counts do not exclude those 21
primes, all larger primes, or non-scalar phases. Nor do they imply
that a true zero exists. This is a new unbounded-order structural
restriction with a bounded diagnostic, not global closure.

## D. Literature and next work

Tate and Voloch, Linear forms in p-adic roots of unity (1996),
Theorems 1-2, gives separation from nonzero torsion sums for a
FIXED p and fixed coefficients. It does not by itself give an
effective bound uniform in the variable prime p in this problem.
Source: https://www.math.canterbury.ac.nz/~f.voloch/Pdfs/root10.pdf
Bacik et al., On the p-adic Skolem Problem (STACS 2026),
https://doi.org/10.4230/LIPIcs.STACS.2026.8, explicitly separates
p-adic root computation from deciding whether a root is rational.

Next: exploit the non-scalar branch by analyzing the two
norm-one phase factors separately; seek an independent inequality
or a global contradiction. Formalize the scalar congruence and
least-prime order constraint using finite ring identities.
The earlier smooth-support audit 49356461839 remains in progress
at this checkpoint; strict baseline 183/183 is unchanged.
Do not treat finite scalar exclusion as an all-index proof.

## Reproduction

From research/global_separation, Python 3.12 with SymPy:
    python scalar_phase_wieferich.py --limit 100000
    python verify_scalar_phase_joint.py

Files and SHA256:
- scalar_phase_wieferich.py: 85195d0f64aaa6f21c45117517af3223e62f30a6f54695e9ed04635e4fdbc5c6
- scalar_phase_wieferich_results.json: d869858b82532a0b6ffb9194b0773562436fe938b77e38386d6fbc15281b6b21
- verify_scalar_phase_joint.py: 07ed3b68be98aa1a904e3970a94831de305f6fff23b634798d6e7cb3a4cce072
- scalar_phase_joint_results.json: 01b458d7cd9f91a348300ccc8f58ec5322a997d42d498aed95c578e7e1ff6b67
