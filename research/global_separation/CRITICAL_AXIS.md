# Critical-axis research, 2026-12-13

## Scope and known-method benchmark
The finite reference dataset is the same 4851 Gaussian order-six inputs.
The prior uncommitted known-method run finished: 2433 UNKNOWN inputs
tested with PR18-style term and cyclotomic criteria at primes <10000.
163 additional certificates (87 cyclotomic, 76 termwise); 66 at primes
<=997. Total 2215 certified zero-free +366 exact zero =2581 resolved,
2270 UNKNOWN. Runtime 259.0327842 s. This matches the reported PR18
count at the same prime ceiling, not the larger union ceiling.
Source: https://github.com/TORNADOG69/skolem-2520/pull/18,
head 491a27a2fbca589dfd760dc774fcf2bf89efae02.
The old known-method Python implementation uses SymPy 1.14.0 for exact
cyclotomic division and independent local-CRT replay. Not a new theorem,
not individual Lean verification. No claim to outperform upstream.
Files benchmark_known_methods.py and benchmark_known_methods_10000.json.

## Exact critical-axis transform
For n=2k>0 the hard sequence is u(n)=n+2 Re(W_n),
W_n=D_n V^n, U=2-i, V=3+2i,
D_n=34 U^n+(4-i)conj(U)^n.
Hence s_n=-W_n/n has Re(s_n)=1/2 iff u(n)=0.
This is an affine normalization, not an implication of the Riemann
hypothesis and not a claim that the zeros of zeta are relevant here.
The extra restriction is the integer lattice for W_n.

Let B=13 and I_n the root of -1 modulo B^n with I_n=5 mod 13.
The homomorphism Z[i] -> Z/(B^n), i -> I_n,
maps V=3+2i to a multiple of B and V^n to zero.
Thus any zero forces W_n=-k+iw and w=-k I_n (mod B^n).
Also |w|<=39*65^k since |D_n|<=39*5^k.
For k>=5, 78*65^k<13^(2k): verify at k=5 and multiply
by 65 on the left vs 169 on the right. Thus at most one w in the
permitted interval; the centered residue is the only possible point.
If it exceeds the bound, the index is excluded. Otherwise exact division
(-k+iw)/V^n determines the only possible D_n and can be compared with
the actual coefficient orbit. This is equivalent to exact testing when
all quantities are constructed, not a proof of a faster algorithm.

For all eleven benchmark pairs z=UV and w'=e U conj(V)
with optional conjugation of the second coefficient, the same argument
applies with B=norm(V), A=norm(U), and |w|<=12*(AB)^k.
The chosen V is primitive, its imaginary coordinate invertible mod B,
B odd (including B=25); the root I_1=-Re(V)/Im(V) mod B is lifted
by Newton/Hensel to B^n. Verify I_n^2=-1 mod B^n.
No branch is chosen numerically. A zero cannot fail the necessary test.

## Results
critical_axis.py and critical_axis_results.json:
- hard indices 4 mod 48 up to 10000: 209 tests, 208 excluded,
  208 unique intervals, only n=4 survives the necessary test, no zeros.
- 2270 remaining reference inputs, 64 even indices per input (2..128):
  145280 tests, 136389 excluded, 139172 unique intervals,
  2783 unique-interval survivors, no actual zeros.
- Controls: retain all 3 positive exact zero indices from the baseline;
  363 zeros at n=0 are outside the normalization and handled separately.
- Python elapsed 11.89038 seconds.
These bounded indices are not additional resolved sequences. In
particular, the already known CRT lower bound excludes the hard sample.
The test calculates full values as controls; timings are not a speed
comparison. For very large n the modulus B^n has O(n) bits. Therefore
this implementation cannot evaluate the first candidate with 5478 digits.

## Lean
CriticalAxisCore.lean: generic integer projected product, modular
axis residue, deduction from product, uniqueness in a short interval,
and equivalence of the real coordinate. The proof of the complete
Hensel lift and linkage to the existing hard-sequence proof is not
included yet. CI checks the new standalone core; see Actions for result.
Existing verified EffectiveABC bound and public preprint unchanged.
The separate experimental OptimizedABC change is not part of this commit.

## Next mathematical question
For the fixed Hensel branch, can one prove an effective lower bound on
the centered residue of -k I_(2k) modulo 13^(2k), greater than 39*65^k
on the surviving CRT progression? Equivalently, a restricted p-adic
approximation problem. The axis alone does not give that bound.
