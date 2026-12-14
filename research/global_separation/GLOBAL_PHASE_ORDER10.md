# Reduced norm envelope: exact phase orders 1 through 10

## Scope and trust boundary

Same sequence throughout:
u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n).
At a hypothetical zero n=4+48j, j>0. For a prime p>997 dividing j,
let e=v_p(j) and let d be the joint order of A^(48j),B^(48j)
in the Gaussian residue ring modulo p. A=8+i, B=-4+7i.

The result below is a mathematical argument with exact computational
certificates and the separately archived compiler-trusted lower bound.
It is NOT yet an end-to-end Lean theorem. The 183/183 strict audit
remains the last accepted baseline. TeichSmoothClosure's integrated
audit 49356461839 is pending at this checkpoint.

## Finite ring proof of norm divisibility (no infinite p-adic limit)

Let R=Z/p^e in the split case (p=1 mod 4), using a chosen square root
of -1, and R=(Z/p^e)[i] in the inert case (p=3 mod 4).
Its residue field has size q=p or p^2 respectively.
The integer map Z -> R has kernel p^e Z. In the split case
the four phases evaluated at one choice of i include both residue
components, so their joint residue order is d in either case.

The residue field is cyclic in its multiplicative group.
m=lcm(4,d) divides q-1. Choose an element of exact order m
in the residue field and a unit lift b to R. The binomial lifting
identity (1+p^k a)^p=1 modulo p^(k+1), k>=1, implies
z=b^(q^e) has z^m=1 and retains the chosen residue, since q=1 mod m.
Its order is exactly m. In the inert case orient the chosen primitive
root (invert if necessary) so z^(m/4)=i in the residue field.
The equality lifts: the kernel of reduction on units has p-power
exponent, hence contains no nontrivial fourth root of unity.
In the split case define i=z^(m/4); then i^2=-1, by the same
uniqueness of the lift of the order-two root. This gives the
required Gaussian evaluation map.

Write j=p^e t. The d-th power of each of A^(48t), its conjugate,
B^(48t), its conjugate is 1 modulo p: raising to p^e is invertible
on the residue field's unit group. Binomial lifting therefore
makes the four actual phases d-th roots of unity modulo p^e.
Reduction is injective on these roots because p does not divide d
and the kernel has p-power exponent. Each phase is consequently
a power of z^(m/d). Their residues jointly have exact order d,
so the four exponents (r,s,t',w) modulo d satisfy
gcd(d,r,s,t',w)=1. Multiplicativity and
A*conj(A)=B*conj(B)=65 give w=r+s-t' modulo d.

Since z has exact order m in the residue field, the values of
Phi_h(z) for proper divisors h of m are units. The factorization
of z^m-1 implies Phi_m(z)=0 in R. Thus evaluation defines a
ring map from Z[X]/Phi_m to R.

The original zero equation at n=4+48j reduces in R to C(z)=0,
where C=4+(126242+68544i)X+(126242-68544i)Y
+(-11884+12737i)Z+(-11884-12737i)W and X,Y,Z,W denote the phases.
The witness file contains, for every exact-order tuple, a finite
product of distinct polynomial conjugates in Z[X]/Phi_m, one of
whose factors is the reduced polynomial for that tuple and whose
product is a nonzero signed integer N. Evaluating that product
at z shows N=0 in R, hence p^e divides |N| in Z.
This avoids any analytic limit or valuation of a number-field norm.
The underlying finite ring facts still need formalization in Lean.

## Exact computational certificate and reduced envelope

The witness table covers all 2756 exact-order tuples for d=1..10.
There are 466 products of distinct conjugate factors. Their absolute
integer values are minimal-field norms, with the full-field norm
equal to the minimal norm raised to the stabilizer size.
Three exact computations agree: multiplication matrix determinant,
product of distinct factors modulo Phi_m, and independent resultant.
The LCM L of all minimal norms has 43532 bits.

Extract full powers of primes <=10,000,000 using an exact sieve.
The independent replay verifies all 474 extracted primes by trial
division and the exact reconstruction of L as the extracted powers
times the unfactored residual Q. Q is retained in full, with no
assumption that it is prime or has any particular factorization.
Powers of primes <=997 are handled by the existing small-prime caps.

For the other 386 extracted primes, determine the exact joint order
P of A^48,B^48 modulo p from the checked factorization of p-1 or
p^2-1. Enumerate EVERY class r mod P with P/gcd(P,r)<=10
compatible with the existing parameter gates. For k=1..v_p(L),
check the period at modulus p^k of the progression j=p^k*t.
The representative t=r*(p^k)^(-1) mod P is exact. The original
readout is checked using Gaussian arithmetic and scalar recurrences.
The independent replay checks 562 local readouts, all phase periods
and the cap derivation. Only primes 5347 and 509689 retain cap 1
among these 386 primes.

Let U=Q*5347*509689. It has 36633 bits. If p>997 divides j with
d<=10, the finite ring argument implies p^e divides L, and the
local checks (if p is extracted) imply p^e divides U.
If p is not extracted then its entire power in L is retained in Q.

Under the hypothesis that ALL prime divisors above 997 of j have
d<=10, factorization gives j | J_initial*U, where J_initial is
the 737-bit small-prime product. Consequently
n<=4+48*J_initial*U, which has 37376 bits and is <2^37767.
Using the stronger joint cap gives 37066 bits. Both contradict
the existing archived lower certificate (native_decide).
Therefore any hypothetical zero requires some prime p>997
dividing j with joint phase order d>=11. This excludes an infinite
class without bounding the sizes of all prime divisors.
This does not prove nonvanishing for unrestricted d.

## Reproduction

From research/global_separation, Python 3.12 with SymPy:
    python global_phase_reduced.py --limit 10 --sieve 10000000
    python verify_global_phase_reduced.py
    python verify_global_phase_ring.py

Files and SHA256:
- global_phase_reduced.py: 2b4e9c2ded05cf6e2b93b477ee3b3196210a8de48e82da3d4c5f9ccdf16005a1
- global_phase_reduced_results.json: 5b75238b6cb191083ba118d554fff3253761ff40aecb05f65f93b760ed3c8c1d
- verify_global_phase_reduced.py: 9de77563fe6f2cc385ad8108cfe9748ddc0aeab910a1223a0da6df2d8142f727
- verify_global_phase_ring.py: aee3a0e4a6d3e8292a78e5f6dbe07e363db1ea3b9e0477b779879deee50d1334
- global_phase_ring_witnesses.json: b035765dc921297621bc83c2f5348c5a203f33e64932af5aa41d7302ce3e29f7

## Next formal steps

1. Inspect actual strict and compiler-trusted audit reports for
   TeichSmoothClosure. Do not weaken existing audit criteria.
2. Generalize the existing arithmetic envelope adapter to C<2^37024
   (743+37024=37767), sufficient for the new U<2^36633.
   Separate arithmetic from finite data and ring lifting.
3. Formalize the finite ring evaluation/product implication and
   the finite-field unit lift, with the exact tuple coverage.
4. Seek a constraint on unbounded orders, or independent orbital
   separation. Merely extending a finite order table cannot prove
   the original sequence globally zero-free.
