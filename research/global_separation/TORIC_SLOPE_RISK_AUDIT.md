# Concrete toric slope and external dependency risk audit (2026-12-14)

Same New Hard order-six sequence throughout. This is not a
nonvanishing proof. No external conjecture, preprint conclusion,
or unresolved numerical height bound has been introduced as a
Lean axiom. The prior 183/183 Galois, 7/7 Mann arithmetic,
16/16 angular, 7/7 universal angular and compiler-trusted
9/9 finite support audits remain unchanged.

## 1. Source and trust checks

Goel, The Skolem Problem Is Decidable in Every Finitely
Generated Commutative Ring, version dated December 14 2026,
https://hexagonmath.org/pdf/2612.01979v1, pp.9,20,21,33:
Theorem 6.3 is derived via Proposition 6.2 from reference [18],
OpenAI's Vojta's conjecture and strong Bombieri-Lang, Theorem A.
This is not a direct use of Alpoege's announced effective
Subspace theorem in this version. Other Goel preprints do use
that announcement, and the 7 December statements-only archive
does contain sorry placeholders; see
https://math.uwaterloo.ca/~mrubinst/alpoge_41_statements/.
Do not transfer trust across different versions or papers.
Goel's paper does not supply the actual numerical constants
for this recurrence; p.32 acknowledges extensive AI authorship.
No complete independent validation of its proof has been done here.

OpenAI Vojta source pinned at 0a7d702ba75d:
https://github.com/openai/math/tree/0a7d702ba75d/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026
Sutherland verification https://math.mit.edu/~drew/vojta/:
all three challenge solution kernels pass, eight individual
checks per challenge pass, all three lake comparator tests fail
on auxiliary proof-term mismatches (proof irrelevance is the
reported explanation). No unqualified all-checks PASS.
Theorem B height_bound_on_open in TruncatedVojta gives existence
of C, not a numerical formula; Theorem A / EffectiveVojta
gives a computable constant and a proper closed arithmetic cut,
not a bound on their sizes. The prescribed-constant variant
still needs control of the computed cut. Appendix explicit
tower bound for three-marked rational line is not a numerical
bound for our surface. Neither the claim that its C must be
tower-sized nor the claim that it fits our budget is justified.

## 2. Classical geometric slope via function-field S-units

Use the explicit smooth pair from TORIC_HEIGHT_TARGET.md:
X=P1 x P1, H=O(1,1), D=four coordinate rulings plus the
(1,1) graph G=xy+x+y+68=0. K_X+D=H. The actual orbit has
|x|=|y|=sqrt(68) and avoids the four geometric exceptional
rulings x=-1,-68 and y=-1,-68, as well as D at an actual zero.

Let Y be any irreducible curve not contained in D or these
four exceptional rulings, and take its smooth normalization
C over an algebraically closed characteristic-zero field.
Let S consist of points above D, s=|S|, g=genus(C), and
L=2g-2+s. All of 68,x,y,xy,-G are nonzero S-units in its
function field. At least one of x,y is nonconstant.
Write L'=s+max(0,2g-2). The established Brownawell-Masser
function-field theorem bounds the height of each ratio of
terms within a minimal vanishing block of k terms by
binom(k-1,2)*L'. Divide the block by the chosen denominator.
Reference Brownawell and Masser, Vanishing sums in function
fields, Math. Proc. Camb. Phil. Soc. 100 (1986), 427-434,
DOI 10.1017/S0305004100066184; convenient explicit statement:
Proposition 3.2 at https://doi.org/10.1007/s10998-023-00515-8.

The five terms sum to zero. A minimal partition is either
a single block of size five, or blocks of size two and three.
Single block: using 68 as denominator gives
deg(x)+deg(y)<=12 L'.
For a partition 2+3, if -G belongs to the pair, the remaining
three monomials are three corners of the square
{(0,0),(1,0),(0,1),(1,1)}. Ratios within that triple include
constant multiples of x or 1/x and y or 1/y, giving <=2 L'.
If -G belongs to the triple, the pair of monomials is an edge
or diagonal of the square. Edge cancellation forces one of
the four excluded rulings. Diagonal cancellation makes xy or
x/y constant, while the ratio of the two remaining monomials
has degree <=L' and has degree exactly deg(x)+deg(y).
The last identity follows from y=a/x or y=a*x and
deg(x^2)=2 deg(x). Thus in every allowed case <=12 L'.
The 10 pair partitions are checked exhaustively in
toric_slope_certificate.py. No prime enumeration.

If g=0 and s<=2, the nonconstant S-units are monomials in
a coordinate on G_m when s=2; if s<2 all are constant.
The condition that G is a unit forces the exceptional rulings
as already established in TORIC_HEIGHT_TARGET.md (also follows
from the block argument with the sharp Brownawell-Masser form
using 2g-2+s). For g>=1, nonconstant functions have a pole,
so L>0. Hence for allowed curves L>=1. For g=0, s>=3,
L'=s<=3(s-2)=3L, and for g>=1 L'=L. Consequently

    deg(x)+deg(y) <= 36 L.

On the normalized curve deg H=deg(x)+deg(y) and deg logK=L.
This establishes a classical geometric slope at least 1/36
for every tested curve. The whole smooth surface has
K_X+D=H, slope 1. Additional smooth birational resolutions
have nonnegative log discrepancies for this SNC pair.
Thus c=1/72 is a safe classical positive slope candidate.
The equivalence to the exact Lean scheme/degree/pseudoeff
definitions, and the Brownawell-Masser application, are NOT
yet formalized. This calculation neither supplies the
arithmetic constant nor verifies the external Vojta proof.

## 3. One additive constant budget, conditional endgame

If the precise Theorem B inequality can be justified for
our height and normalized counting model at a hypothetical
zero, with c=1/72 and K=Q(i), then
  (n/2*log(65)+log(68))/72 <= log(n)+2+C.
Here 2 safely majorizes the fixed normalized discriminant;
any additional normalization offsets must be included in C.
Since log65>4, the left side exceeds n/36.
Let 2^b<=n<2^(b+1). For n>=2^37767, b>=37767 and
log n+2 < b+3, as log2<1. The elementary induction
256*(b+3)<=2^b for b>=16 proves log n+2<n/256.
If C<=2^37761, then C<=n/64. So
  log n+2+C < 5*n/256 < n/36
(36*5=180<256), contradiction.
A real C can be replaced by an integer upper majorant if
one is certified within the budget. This is sufficient,
not necessary, and NO value of C has been calculated.
ToricSlopeArithmetic.lean checks the integer part of this
conditional argument. CI 49382757847, commit
1819c1b30bd094a2583375be20273083556d2eb1, pending.
No new axiom. The previous ToricHeightBridge six-lemma
audit 49378129425 has not yet returned a completed result.

## 4. Audit rule and actual next obligation

Do not call the sequence solved on an existence theorem for
C, a tower upper bound, a claimed general algorithm, or a
Lean theorem whose key inequality is an input hypothesis.
The direct surface route avoids the unneeded general Goel
ratio reduction, but still requires independently justified
arithmetic Vojta and a certified C<=2^37761 (or a small
prescribed cut with certified avoidance by the actual orbit).
The geometric bound and arithmetic endgame are concrete
progress; global arithmetic separation is open.

Reproduction: python toric_slope_certificate.py
Finite checks and source SHA256:
- ToricSlopeArithmetic.lean: d84cc80f48c4b82a680bbf6be165cbba1c22332296d958bffa736e2c654a0f83
- toric_slope_certificate.py: 16bdad42ca589abfee43734d29b28051f2545c1bf0da52036ab2a815b5ab3411
- toric_slope_certificate.json: 0b23398373849a2b744bfac71bff748ad2335570070c0379745ff9a2686d1882
