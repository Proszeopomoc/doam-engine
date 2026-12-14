# Global phase-order envelope for the original New Hard order-six sequence

The target remains nonvanishing of u(n)=n+68 Re((8+i)^n)
+2 Re((4+i)(-4+7i)^n), for every natural n.
At a hypothetical zero the existing gate requires n=4+48j.

## Verified baseline

CI 49347165598 (job 151858102178) on 2d1366f completed:
EXPLICIT AXIOM AUDIT: 183 / 183 PASS.
Both bit budgets and both index adapters passed; the phase link
is axiom-free. The original strict audit remains unchanged.

## Finite-support closure candidate

TeichSmoothClosure.lean attempts to derive
hard(4+48j)=0 -> exists prime p>997 dividing j, combining
the complete finite phase table, factorization, and archived lower
certificate. It uses the 743-bit initial cap, which is sufficient.
The new separate workflow teich-smooth.yml checks the original strict
Galois audit and then the candidate with explicitly named native_decide
certificates. It does NOT turn native_decide into a standard axiom.
No candidate theorem is counted as verified before CI succeeds.

## Global phase-order argument (mathematical, not yet Lean formalized)

For p>997 dividing a hypothetical j let e=v_p(j), and d be the
order of (A^(48j), B^(48j)) in the product of two unit groups
of Z[i]/p, with A=8+i, B=-4+7i. Their norms are 65, hence
they are units. Conjugate phases have orders dividing d.
In the split case d divides p-1, and in the inert case p^2-1.

In a p-adic field containing i, decompose each base as a
Teichmuller root of unity times a principal unit. If p^e divides j,
the principal-unit part raised to 48j is 1 modulo p^(e+1).
Let X,Y,Z,W be the torsion phases of A,conj(A),B,conj(B)
respectively, raised to 48j. Each is a d-th root of unity;
XY=ZW since A*conj(A)=B*conj(B)=65 and the section is multiplicative.
At an actual zero, the algebraic integer
C=4+(126242+68544i)X+(126242-68544i)Y
+(-11884+12737i)Z+(-11884-12737i)W
satisfies C=-48j modulo p^(e+1), so v_p(C)=e.
For d<=9, C belongs to Q(zeta_lcm(4,d)). This field embeds
into the relevant unramified p-adic field since lcm(4,d)
divides p-1 or p^2-1 respectively. Its absolute integer norm
is divisible by p^e: the chosen embedding contributes valuation
e and other conjugates have nonnegative valuations. All norms
in the finite d<=9 table were independently checked nonzero.
Thus p^e divides the LCM of the absolute norms in that table.

The exhaustive tuples are (r,s,t,r+s-t mod d), for all
r,s,t modulo d, where phases are powers of a primitive d-th root.
2025 configurations for d=1..9; 398 distinct nonzero norms.
Two exact algorithms agree: polynomial resultant and Bareiss
determinant of the multiplication matrix. The LCM has 36102 bits.
Under the hypothesis that ALL prime divisors p>997 of j have d<=9,
j divides the product of the small-prime cap and this LCM.
The exact bound on 4+48j has 36844 bits using the initial cap,
or 36534 bits using the joint cap. Both are below 2^37767,
hence below the archived lower threshold (native_decide).
Consequently, conditional on the archived certificate and the
mathematical p-adic bridge, any hypothetical zero requires some
p>997 dividing j with order d>=10. This is a new necessary
condition covering unbounded prime sizes, NOT global nonvanishing.

The arithmetic envelope is also represented in the new Lean
candidate. The full p-adic/norm implication remains to formalize.
No global closure, general Skolem solver, or novelty claim.

## Reproduction

From research/global_separation:
    python global_small_phase_orders.py
    python global_phase_norm_lcm.py --limit 9

Files and SHA256:

- global_small_phase_orders.py: e9198023bd6e220596acfb63e1111e0e27e33fe7ae292503971d1ae005b8bc67
- global_small_phase_orders_results.json: ec0ef41a0a3190185153f13fb1c67d55875bde433514bfa732c63506e407cba0
- global_phase_norm_lcm.py: 5c5ae95a1c5e43268598d353dc30ff0336fe2e8c606751ce2df22e56a6706129
- global_phase_norm_lcm_results.json: dfa4e1a26663757fd58d6dd6551fb9db810aca6dec0490189e5c179e01a5c1dc
- TeichSmoothClosure.lean: 2dcfdf24ba181f3fb304f3a0fbf65b3351618192215a92c21cea8daba3b17038
