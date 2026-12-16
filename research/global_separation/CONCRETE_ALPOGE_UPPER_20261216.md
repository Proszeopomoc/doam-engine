# Concrete upper bound from the independently audited Alpoge ABC statement
2026-12-16. Baseline 2c4d874. Only the original New Hard order-six sequence.
No new prime scans, no changes to the recurrence or existing archive.

## External source and trust
Andrew Sutherland's MIT verification, updated 2026-12-16 16:08 UTC:
https://math.mit.edu/~drew/alpoge-anon-claude/
The report states all 41 published statements, 448 target checks, and
50 whole-closure replays passed; every target uses standard Lean axioms.
The report explicitly distinguishes checking statements from validating
their intended mathematical meaning. Relevant original statement:
https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/statements/AbcInequalityRationals.lean
The corresponding proof is linked by the MIT verification. The statements
file alone has sorry; the independently audited proof is a different file.
The rational ABC statement uses the natural radical (product of prime
factors), coprime positive a,b, a+b=c, epsilon=1/(m+1),
K=tower 3 (12*m+90), with tower(0,x)=x and tower(h+1,x)=2^tower(h,x).
For m=7, K=2^(2^(2^174)), so put T=2^(2^174), K=2^T.
Then c^8 <= K^8 R^9, by raising the positive real inequality to power 8.

## Exact concrete improvement
Reuse UpperTightCore.sharper_triple and radical_gap_tight for a hypothetical
zero n=2*k>=2^31. They give a positive primitive ABC triple, c>=4^n,
R=rad(abc), R^699<c^619. No new radical-gap estimate is assumed.
Raise c^8<=K^8 R^9 to 699 and use the radical gap raised to 9:
c^5592 < K^5592*c^5571.
Cancel c^5571>0, obtaining c^21<K^5592.
Then 2^(42*n)<=c^21<2^(5592*T), hence 7*n<932*T.
In particular n<134*T=134*2^(2^174). For n<2^31 this bound is automatic.
This is dramatically smaller than the previous Htight
2^(2^(3*2^27960000)), but remains far larger than the archive lower
bound 2^37767. It is not a solution of the concrete sequence.

## Local Lean
Lean 4.34.1; ConcreteAlpogeUpper.lean 7/7 and ConcreteAlpogeBridge.lean
2/2 PASS, standard axioms only, no native_decide, no sorryAx.
Rebuilt existing GlobalSeparation, UpperRoutesCore, ConditionalUpperCore,
EffectiveABCOrbitCore, HardABCBridge, UpperTightCore unchanged on this
toolchain; all exit 0. No rerun of archived prime or CRT numerical searches.
The new bridge uses the actual hard sequence and existing sharper_triple,
with explicit RadicalLaws and ABC8 premises. The mathematical substitution
of the published rational ABC statement is as above; its massive external
proof closure is not imported locally. Keep symbolic T in Lean; the first
attempt to evaluate a giant power triggered Nat.pow panic, repaired
by a symbolic inequality. ConcreteAlpogeRadical is an optional attempted
Mathlib adapter, not counted as verified unless its own exit 0 is observed.

## Next
Do not generalize the solver or repeat finite phase scans. The concrete
global task remains exclusion of v13(n-gamma13)=n on the surviving tail,
or an independent upper cutoff below the archived lower bound. Even the
new explicit bound has on the order of 2^174 bits, far beyond practical
CRT digit lifting. No claimed global nonvanishing or percentage complete.
