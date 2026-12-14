# Angular-scale separation and all-phase Fermat quotient

## Scope and trust boundary

Same New Hard order-six sequence:
u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n).
At a hypothetical zero n=4+48j, j>0. Let p>997 divide j,
and e=v_p(j)>=1. A=8+i, B=-4+7i; N(A)=N(B)=65.

This note proves mathematical identities with an exact computational
diagnostic. The entire argument is NOT yet Lean-formalized, and it
does not give a global upper bound or a proof of nonvanishing.
Strict baseline 183/183. Independent Mann arithmetic CI 49364357207,
job 151919827929, completed 6/6 PASS. The integrated smooth-support
CI 49362415766 was still in progress at the time of this note.
No audit rules changed.

## 1. Generalized Fermat quotient for all phases

In the Gaussian ring over Z_p (product ring in the split case),
set a=A^48/65^24, b=B^48/65^24 and r0=65^24. Both a,b have
norm one. For x=a^j,y=b^j and R=r0^j the exact normalized readout is

u(4+48j)/4 = 1+12j+R*(Re(CA*x)+Re(CB*y))/2,
CA=126242+68544i, CB=-11884+12737i.

Use the multiplicative Teichmuller section componentwise in
the split case, or in the unramified quadratic extension in the
inert case. Let X,Y,Rt be the torsion lifts of a^j,b^j,r0^j modulo p.
X*conj(X)=Y*conj(Y)=1; Rt belongs to Z_p and Rt^(p-1)=1.
Put D=(CA*X+conj(CA)*X^(-1)+CB*Y+conj(CB)*Y^(-1))/4.
This is a scalar in Z_p, since the expression is conjugation invariant.
The angular factors are two components of the same orbit j, not
independent free variables in the actual recurrence.

Because p^e divides j, binomial lifting gives a^j=X, b^j=Y
and r0^j=Rt modulo p^(e+1). The actual zero equation implies
Rt*D=-1-12j modulo p^(e+1), in particular D is a unit.
Raise to p-1. Since 2e>=e+1 and p-1=-1 mod p,

D^(p-1)=1-12j modulo p^(e+1).

It follows that

    e=v_p(D^(p-1)-1),
    j=-(D^(p-1)-1)/12 modulo p^(e+1).

The notation in the second line means multiplication by the
inverse of 12 modulo p^(e+1); it is not ordinary integer division.
All phases, not just scalar phases, satisfy these identities.
D depends on p and the angular phase. It is not a fixed integer
base across primes. In the scalar case this specializes to the
earlier two-base Wieferich restriction.

For a compatible phase modulo p, D^(p-1)-1 is nonzero in
characteristic zero: otherwise D is a root of unity; choose
Rt=-1/D (also a root of unity) and form the four phases
Rt*X,Rt*X^(-1),Rt*Y,Rt*Y^(-1). The all-order Mann theorem in
GLOBAL_MANN_TORSION.md would then contradict C=0.
Thus the valuation is finite, without an assumed uniform bound.
Tate--Voloch (Linear forms in p-adic roots of unity, Theorems 1-2
and section 4, especially Proposition 4, pp.13-14 of the preprint)
does not provide a useful uniform estimate in the variable prime p.
Reference: https://www.math.canterbury.ac.nz/~f.voloch/Pdfs/root10.pdf.
Read the original paper; no external theorem is a Lean axiom.

## 2. Linear-size phase enumeration

Let S be the exact joint order of a,b modulo p. The norm-one
group has order p-1 for split primes and p+1 for inert primes.
Therefore S divides p-1 or p+1, respectively. Let g=r0^S mod p,
G=ord(g) dividing p-1, and M=S*G. M is an exact period of the
normalized tuple; it need not be the minimal original readout period.
For j=r+S*k, 0<=r<S, both angular components are fixed and
the scale is r0^r*g^k. For each r there is at most one k modulo G
satisfying the necessary equation

    g^k = -(r0^r*D_r)^(-1) mod p.

If D_r=0 there is no solution. Construct a table of the G distinct
powers of g, then walk all S angular phases by multiplication.
This enumerates EVERY phase for which the correction readout plus 4
is zero modulo p, as required if p divides j. The number of table
steps is S+G<=2p, rather than the direct product S*G, ignoring
the cost of modular inversions and subsequent valuation checks.
No claim of a runtime speedup equal to the step ratio.

For each resulting phase, compute the torsion lift of a^r and b^r
modulo p^k by raising to (p^2)^(k-1). This exponent fixes the
residue and kills the principal-unit error modulo p^k.
Determine the first nonzero digit of D^(p-1)-1. The script aborts
without claiming a cap if it cannot resolve the valuation within
its explicit limit. Then CRT gives the unique j class modulo
M*p^(e+1). At this class p^e exactly divides j. It is a necessary
condition on any actual zero. In fact it is also sufficient for
the local congruence mod p^(e+1): both Rt*D and -1-12j are -1
mod p, and raising to p-1 is injective within that unit coset
modulo p^(e+1). Directly check the original readout and an
independent scalar recurrence, as well as a shift of the last digit.

The independent replay uses unnormalized powers of A,B to
recover every phase, and a different lift exponent
E=p^e*(p^e)^(-1) mod (p^2-1), where the inverse is the least
positive residue before multiplication. More explicitly E is
a multiple of p^e and E=1 mod(p^2-1). This lifts the same
torsion phases modulo p^(e+1). The code verifies E's two
congruences. No assumed equality of independent analytic roots.

## 3. Exact results for 997<p<=10000

1061 primes, 665360 angular steps and 843133 scale-table steps.
Their full periods total 487435025. Direct full-period enumeration
for all 135 primes up to 2000 checks 4079866 entries; no discrepancy.
Independent unnormalized replay reconstructs all 1061 tables and
73247 phase/valuation classes, including 73234 with e=1 and 13
with e=2. Thus e=1 is not a universally valid local cap.
All computations exact; 23627 classes on 493 primes satisfy
the prior gates j=435 mod1300, j=2 mod7 and j=12 mod17.

## 4. Ascending propagation and 10000-smooth restriction

Every prime divisor q of M is strictly smaller than p, because M
divides a product of p-1 and p+1, and p+1 is even. For any necessary
class j=x mod L (L=M*p^(e+1)), factor gcd(x,M). Each q^k in that
gcd is forced to divide every member of the class. Process large
primes in increasing order; reject a class if a forced smaller
power exceeds the already certified cap, or if its forced power
has no compatible phase among the earlier surviving classes.
Compatibility is equality mod gcd of moduli. For q<=997 use the
prior joint table; for 997<q<p use the earlier angular classes.
This is an induction preserving every hypothetical actual zero;
no circular dependence or assumption of smoothness for the local caps.
The witness JSON stores every rejection and the resulting classes.

3302 phase removals after the index gates: 3298 forbidden caps and
4 incompatible small-prime phases. 20325 classes on 480 primes remain.
Across all 1229 primes <=10000: 701 cap 0, 525 cap 1, 3 cap 2.
The only cap-2 primes are 263,3659,5387. This is an upper cap,
not a claim that the squared primes divide an actual zero.
480 primes can locally be the least divisor above 997; the
smallest such prime is 1031. These are not candidates for zeros.

Let J be the product of p^cap_p for all primes <=10000. It has
6320 bits; 4+48*J has 6325 bits. If every prime factor of a
hypothetical j is <=10000, factorization gives j|J, and

    n <= 4+48*J < 2^6325 < 2^37767 <= archived L.

Thus the exact computation plus the mathematical local argument
and archived native_decide lower certificate excludes all
10000-smooth parameters. Any actual zero would require a prime
factor greater than 10000. This does not exclude arbitrary large
prime factors, and is not end-to-end Lean-verified.
The added angular10000_bit_budget lemma encodes only the exact
finite product arithmetic; it does not derive the cap table.
Pending separate strict arithmetic CI.

## 5. Next obligation

A uniform usable valuation estimate in p for the actual angular
orbit, or an independent orbital inequality, remains missing.
Merely assuming e<=1 for all p (already contradicted as a local
rule) or extending finite prime tables is not a global proof.
Use the exact phase/digit description to look for structural
constraints that exclude unbounded prime supports. Keep all
verified baselines and explicitly mark compiler-trusted premises.

## Reproduction

From research/global_separation, Python 3.12 with SymPy:
    python angular_fermat.py --limit 10000 --brute-limit 2000
    python verify_angular_fermat.py
    python angular_fermat_joint.py

Hashes:
- angular_fermat.py: 298f716b99f7bd46d29ce1e4d074261537df66c65041de419adc5233cb1bc5bf
- angular_fermat_results.json: 94cd2a2647eac030f95c3df7bc8755f8b129e399d9f1d2a926b1b7b9230768de
- verify_angular_fermat.py: fd66dff337fe078c22da61add4725c76034ef1c07e4c6e0bc0a12147ab011387
- angular_fermat_joint.py: 4bbc864d2700899e5f559ae7d5f31499e7cfc8b3043fecda6744d844325277f3
- angular_fermat_joint_results.json: 644b84157d3e80ae7c84618538dc6df290b8e2ebf2ed29882eeb23085615fed4
- TeichMannArithmetic.lean: 00629bb935a4e5bb498bb272e025c22c22d3f6a3586a163eff3051e8181a4e21
