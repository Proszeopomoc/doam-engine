# Direct specialization of the rational ABC logarithmic cutoff (2026-12-16)

Baseline 253674b, original New Hard only. No new prime search, CRT lift,
factorization or solver generalization.

## External proof inspection

Pinned readable edition: AndrewVSutherland/alpoge-anon-claude,
91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14 (paths below relative to
projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/).
Independent verification: https://math.mit.edu/~drew/alpoge-anon-claude/
The published rational ABC statement is checked by the external auditors;
the intermediate lemmas below are in its checked proof closure. We have
inspected source definitions and the chain, not imported its full closure
or independently rechecked that external proof in our local Lean.

- AbcOverRationals/RationalAbcTheorem.lean, theorem
  abc_and_logarithmicRadicalBound, calls the uniform budget and
  log-radical theorem.
- TowerConstants/UniformPrimeVanishingOfLiftingInputs.lean, theorem
  abcStatementAbcInequality, constructs "above" directly from
  idealMembership and uniformPrimeVanishing_of_lifting_inputs.
- ExplicitBoundsAssembly/LogRadicalBoundOfUniformBudget.lean,
  logRadicalBound_of_uniform_budget, supplies idealMembership.
- AbcOverRationals/TripleLogb.lean: depthSize(j)=4*j-j/11-2,
  depth(j)=2^depthSize(j), and exact logRadicalCutoff.
- AbcOverRationals/EncodingVar.lean: LogRadicalBoundAbove(j,B)
  for positive coprime a+b=c and B<=log(c) gives
  (1-1/j)*log(c)<log(rad(abc)).
- TowerConstants/DepthCondition.lean, DepthCondition_2;
  TowerConstants/DepthSuccLeSucc.lean, depthSuccLeSucc.
  Given SizeDepthCondition (proved by cardInProof in
  ExplicitBoundsAssembly/OneLeTwoPowPowAdd.lean), j>=2, K>=1,
  and L(d,m)<=m^K for all m>=2^(d^2), d=depth(j)+1,
  it bounds the cutoff by
      2^(2^28*j^2*(j+300)*d^2*K).
- TowerConstants/AbcStatementTowerCondition.lean: the actual L is
  arithmeticInProof_7(d,m)=((100*m^3)^200*3^(100*d^2))^
  (maxInProof_5(d)*530).
  The definition of maxInProof_5 is 84*d+94+max(max d 10)2000
  (ResidueGeometry/ResidueBoundAssembly/DisjointUnion.lean and
  AbcPolynomialMethod/MultiPrimeLifting/CastOfNatExpLog.lean).

## New direct arithmetic specialization

The previous certified gap for a hypothetical zero on n>=2^31
is R^699<c^619, c>=4^n, for the primitive triple from UpperTightCore.
Since 9*619=5571<5592=8*699, it implies R^9<c^8.
Choose j=9, the smallest integer j for which the existing
619/699 ratio is less than 1-1/j. The external logarithmic theorem
would contradict this for log(c)>=B. We do not need the intermediate
conversion to an ABC multiplier or its extra slack in exponent.

For j=9, d=2^34+1=17179869185. For m>=2^(d^2),
100^200<=2^1400<=m and 3^100<2^159, so
(100*m^3)^200*3^(100*d^2)<=m^(1+600+159)=m^760.
Use K=760*(85*d+94)*530=588204361193893200.
Then DepthCondition_2 gives B<=2^E for
E=2^28*9^2*(9+300)*d^2*K
 =1166410236313396069504678092037548898177756692480000.
Exact Python arithmetic on owner PC: 37767<E<2^170 and 20*E<2^174.
For n>=max(2^31,B), log(c)>=n>=B; contradiction.
Thus n<2^E for any zero (including the small indices), via the inspected
external intermediate theorem. Relative to 253674b, the logarithm
of the upper bound is reduced by a factor exceeding 20, not the
index interval by 20 percent. No direct construction of 2^E needed.
Still E far exceeds 37767, so the existing lower cutoff does not close
the problem. This is a refinement using the external proof, not an
independent 13-adic separator and not a complete solution.

## Other audited external routes

SkolemProblem.lean: skolemExplicit at N=6, M=1799543 includes tower 4
at 6+6+720+440=1172 nested under two additional powers; its bound is
much worse. The simple-recurrence positivity result does not apply
directly to the repeated root 1. EffectiveSubspace.lean's
singleBound and small-hyperplane condition have not furnished a smaller
concrete threshold. FourTermEquation.lean concerns four powers,
not the actual five-term sum including n, and uses Ackermann bounds.
EffectiveRidout concerns approximation to real algebraic numbers,
not the actual unknown algebraicity of our 13-adic root.
Do not declare a general decision algorithm to be a solved instance.

## Trust and next step

Local arithmetic source ConcreteDirectABC.lean is separate from the
external proof. Only declarations with confirmed exit 0 and inspected
axiom lists may be counted as verified. No native_decide needed for
the small constants. External cutoff and radical premise remain
visible until a direct import/adapter is checked.
No changes to the earlier checkpoint or archives. Continue only
if a genuinely independent separation or new sufficiently sharp
bound is obtained; do not extend scans or merely count equivalent
reformulations as closure.

## Completed local audit
ConcreteDirectABC.lean: 9/9 printed declarations PASS, Lean 4.34.1,
exit 0, runtime 23.60s. Standard axioms only, no native_decide or
sorryAx. First attempt stalled, stopped only that process; removed the
unnecessary concrete instantiation of the giant power and repaired
symbolic power rewrites. The generic growth lemma and exact constants
are now checked separately. Existing UpperTightCore dependency reused.
The local proof links the actual hard sequence to the integerized
Threshold9 and RadicalLaws premises. It does NOT import the external
DepthCondition_2 or its upstream proof; numerical specialization above
uses the inspected external source. Log transcribed from the successful
terminal output, not an earlier failed run.
