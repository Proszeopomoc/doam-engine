# LLL and block Hensel clock — research record

## Starting point
The hard instance is the order-six sequence beginning 76,499,4134,37393.
Use the exact hybrid CRT certificate in hybrid_results.json, with first tail
candidate r and modulus L (both 436 digits). All true zero indices must be
in r+kL, k>=0, conditional on the earlier verified arithmetic chain.

## LLL: homogeneous joint returns
lll_returns.py computes certified rational intervals for atan using an
alternating series and Machin's identity, then rounds the two phase increments
on the hybrid progression to integers at scale Q=10^96. It verifies the
rounding, lattice determinant, lattice membership, and exact rational
Gram-Schmidt inequalities. The minimum Gram-Schmidt norm bounds every
nonzero lattice vector from below. A proposed simultaneous return for
1<=k<=K, with both wrapped phase errors <=eps turns, would give a nonzero
lattice vector with squared norm at most (S*K)^2+2*(Q*eps+K/2)^2.
The exact comparison excludes the following pairs:
K=10^6, eps=10^-4; K=10^12, eps=10^-7;
K=10^24, eps=10^-13; K=10^48, eps=10^-25.
This is a homogeneous return bound, not a separation bound from the
moving Mobius target T(X). The LLL/interval checker is not formalized in Lean.
Classical Baker bounds on individual linear forms in logarithms do not
directly furnish an effective bound for the full four-dominant-root
cancellation. No new upper bound is claimed.

## Block lift
For p=17 let a=v_p(L)>=1. At each step choose b=min(2a+1,goal).
Verify both Gaussian root jumps z_j^L=1 mod p^(a+1).
Since 2(a+1)>=b, their squared differences from 1 vanish modulo p^b.
Thus the orbital correction along r+tL is affine modulo p^b, for all t>=0.
Set v=u(r) mod p^b and slope=(u(r+L)-v) mod p^b.
Verify v and slope are divisible by p^a, and slope/p^a is a unit modulo p.
The single block digit
t=-(v/p^a)*(slope/p^a)^(-1) mod p^(b-a)
is therefore unique. Update r to r+tL and L to L*p^(b-a).
The old progression is preserved, and all actual zero indices satisfy the
new progression. Verify each new residue directly modulo p^b and finally
verify u(r) mod the entire new modulus is zero (not u(r)=0).

On DESKTOP-688UDEC the run to exponent 4096 took 12 block lifts,
478.6584228 seconds for the lift loop. The whole process (including final
combined-modulus check) reported 554.99 seconds. The residue and modulus
each have 5475 decimal digits. The residue begins 11873982792529963116.
This gives a necessary lower bound of approximately 1.187398279e5474
on any true zero index, not an upper bound or a proof that a zero exists.

Independent digit-at-a-time comparisons at target exponents 32 and 64
gave identical residues and moduli. At 32: 5 vs 31 steps, 0.0811 vs 0.3860 s.
At 64: 6 vs 63 steps, 0.1366 vs 1.1088 s. Single-run Python timings only.
The block implementation is specific to the hard instance at this stage.
No general speedup claim against optimized p-adic algorithms.

## Lean
BlockClockCore.lean proves block_linear for arbitrary Gaussian coordinates,
assuming h*h=M*s. Lean 4.35.0 exit 0; axioms propext, Classical.choice,
Quot.sound. The 12-step concrete Python certificate is not fully reflected
into Lean. The imported LiftingCore.lean has its own existing formal checks.

## Reproduce
From this directory with Python 3.12: lll_returns.py, block_hensel.py,
block_clock_comparison.py (retain/move previous JSON outputs first).
From root: lean -o LiftingCore.olean LiftingCore.lean;
set LEAN_PATH to repo root; lean research/global_separation/BlockClockCore.lean.
Reports contain the exact integer chain and rational lattice data.
Stable v1.1.0 and public preprint unchanged.
