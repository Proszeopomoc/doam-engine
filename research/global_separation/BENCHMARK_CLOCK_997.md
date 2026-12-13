# DOAM extended benchmark: exact CRT clock + phase obstruction
2026-12-13. Research branch, not yet stable engine release.

## Results
Reference: benchmark_results_v11.json, 4851 structured Gaussian LRS inputs.
Baseline: 1758 certificates, 366 actual zeros, 2727 UNKNOWN.
New run on DESKTOP-688UDEC, Python 3.12:
- All 2727 previously unresolved inputs processed.
- 294 new exact CRT/phase certificates, 2433 UNKNOWN, no new actual zero.
- Total including retained baseline: 2052 certificates + 366 zeros = 2418
  resolved (49.85%); 2433 unknown.
- Runtime 115.7461413 seconds.
- Prime search through 997 inclusive vs original prime limit <44.
  This is an expanded search and a different method, not an equal-budget
  speed comparison. Four new certificates use anchor 43; the remaining
  290 use anchors above the former prime limit. No claim to beat the
  upstream reference method.
- No stable result was changed. The previous known cases were retained,
  not rerun with the new criterion.
- New certificates replayed in verify() using actual Gaussian state
  returns and full integer exponentiation along the previous L.
- Individual certificates are not yet fully reflected into Lean.

## Certificate proof and checking
For each root pair compute a closed modulus M containing all phase
periods D(p), p<=997. The CRT schedule builds a single admissible
tail residue r mod M. At the step q^j, E=q^(j-1)D(q) for odd q
(and 2^(j-1) for q=2), E divides the current L. Verify actual root
state returns at T+E modulo q^j (q=2 uses q^j/2 because the correction
has factor 2). The correction at any n>=T in the old class is fixed
modulo q^j. The linear term fixes the unique next digit. All prefix
indices are checked exactly. The verifier independently repeats
the CRT chain using the full previous period L, rather than the
discovery shortcut E. No period is enumerated.

For an anchor prime p not dividing the Gaussian root norms,
the phase period D(p) divides M. At every remaining possible zero
n, root powers z_j^n (including conjugates) have a fixed residue-field
pattern modulo p: split prime uses one embedding of i into F_p;
inert prime uses F_(p^2). Partition into groups of equal values up to
a Gaussian unit e in {1,i,-1,-i}. Require every exact Gaussian
coefficient sum, weighted by e relative to its group representative,
to vanish. For n=p^k*m, p not dividing m, inverse Frobenius gives
z_j^m=e'_j*z_rep^m in the residue field, with (e'_j)^(p^k)=e_j.
For the split case lift the embedding by Hensel to p^(k+1).
The binomial congruence then gives z_j^n=e_j*z_rep^n
mod p^(k+1) in the corresponding ring. Exact coefficient sums
cancel, hence the integer correction is divisible by p^(k+1).
But n is not. Therefore u(n) cannot be zero. This uses the existing
p-adic cancellation criterion with the new exact CRT gate.
No claim of a novel general solution to Skolem's problem.

## Separate generalization of EffectiveABC: all 11 root pairs
benchmark_abc_structure.py finds exact decompositions of all pairs:
z=U*V, w'=e*U*conj(V), where w' can be w or conj(w) and e is a unit.
When conjugating w, conjugate its coefficient d as well.
A=norm(U), B=norm(V), 13<=B<128, and 2*A^26<B^24
verified by integer arithmetic for all eleven pairs. Every coefficient
in the fixed benchmark has norm<=36. Tested 29106 exact identities
over the 4851 inputs and six indices.

For any zero n=2k>=131072, let
D=c*U^n+conj(d'*e^n*U^n), W=D*V^n=-k+i*w,
N=norm(D), C=norm(W)=k^2+w^2=B^n*N.
By the norm triangle inequality N<=144*A^n. Since k>0,
N>=1. Since C>=B^n>k^2, w is nonzero.
Divide the three positive numbers k^2,w^2,C by their gcd d0<=k^2;
write a',b',c' for the primitive triple, R=rad(a'b'c').
Then c'>=C/k^2 and R<=B*k*abs(w)*N<=B*k*sqrt(C)*N.
Consequently
 R^50/(c')^49 <= B^50*k^148*N^50/C^24
                 = B^50*k^148*N^26/B^(24*n)
                 <= B^50*144^26*k^148*(A^26/B^24)^n.
The last expression is <2^558*k^148/2^n.
At k>=65536, 2^558*k^148<=2^k: exact base case and
(k+1)^148<=2*k^148 by the decreasing ratio bound at 65536.
Thus R^50<(c')^49. Also k<2^k, so c'>=B^n/k^2>4^n.
The independently verified EffectiveABC.log_radical_bound with
eta=1/50 contradicts that radical inequality when
n>=heightThreshold(1/50). Thus all benchmark inputs have an
effective common upper bound max(131072,heightThreshold(1/50))
from the same ordinary mathematical argument. No finite search to
that bound is practical. No full generalization to arbitrary LRS,
and no claim of end-to-end Lean verification for the eleven pairs.
This upper bound adds no entries to the resolved count above.

## Files
benchmark_clock.py, benchmark_clock_997.json
benchmark_abc_structure.py, benchmark_abc_structure.json
Run from the root using Python 3.12. Outputs are created exclusively;
retain/move the prior output before rerunning. The existing stable
engine and public paper are unchanged.
