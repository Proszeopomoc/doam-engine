# OCO upper-bound and three-route audit (2026-12-16)

Lean 4.34.1: both modules exit 0; four new declarations, standard axioms only. Running audit count: 98.

OCOUpperBridge.numerical_obstruction: the two existing numerical height/radical inequalities alone do not imply the eta=1/8 gap. The witnesses are numerical countermodels, not actual ABC triples or zeros.

OCOThreeRoutes.support_disjoint: gcd(j,1+12*j)=1. Next obligation: derive incompatible prime support constraints for the actual recurrence, not merely coprimality.

OCOThreeRoutes.joint_contact: product divisibility from two local divisibilities. Next obligation: construct actual integer contact quantities with a joint upper bound. No independence or global separation follows from multiplication alone.

OCOThreeRoutes.norm_separator: a positive integer divisible by 13^n cannot be smaller than 13^n. Next obligation: construct a nonzero norm satisfying both inequalities for the actual orbit.

No new upper bound, no zero exclusion beyond the existing certificates, no new prime scan. Original proof unchanged. These are scaffolding lemmas, not completion of the three routes.

## Exact 13-adic zero depth

OCOExactZeroDepth.lean: strict PASS Lean 4.34.1, exit 0, standard axioms only. At a hypothetical zero on n=4+48*j, hard_zero_parameter_mod25 implies 5|j. The archived match_cross_cofactors then gives q13=133 mod325, hence 13 does not divide q13. The existing norm identity gives N=13^n*q13, so v13(N)=n exactly. Audit count 99. This does not exclude that equality and does not prove a global separator. The stronger 40*v<=39*n target and apply? search did not close; apply? emitted sorryAx, not a certificate. No new upper bound.

## Exact contact dichotomy

OCOContactDichotomy.lean: strict PASS exit 0. Two additional declarations (the earlier exact-depth theorem is repeated in this standalone file, not counted again). For every j>=1 and n=4+48*j, v13(N)<=n and v13(N)=n iff hard(n)=0. For every even n=2*k>=52 with hard(n)!=0, v13(N)=v13(n*hard(n)). These establish a sharp ceiling and the nonzero branch, not strict separation. Excluding equality is logically equivalent to the original zero problem on the gate, so no independent separator has been obtained. Audit count 101. No new upper bound or scan.

## Contact valuation gap

OCOContactGap.lean: four declarations strict PASS, Lean 4.34.1 exit 0, standard axioms only. For even n=2*k>=256 on the nonzero branch, 8*v13(N)<7*n follows from the integer scalar bound and exact exponential margin. For n=4+48*j, j>=6, the dichotomy 8*v13(N)<7*n or v13(N)=n uses the explicit exact-depth premise already proved in OCOExactZeroDepth.lean. Thus the interval [7*n/8,n) is excluded, but equality n is not. This does not exclude any new zero indices or improve the existing index bounds. Audit count 105 unique declarations. No new scan.

## Split-13 finite root isometry

OCO13RootLift.lean: four declarations strict PASS, Lean 4.34.1 exit 0. For fixed integer I=5 mod13, the actual split-unit expression F_I preserves all congruence depths: 13^h divides F_I(l)-F_I(j) iff 13^h divides l-j (j<=l). Each level has exactly one residue j<13^h with F_I(j)=0 mod13^h, constructed by lifting one digit, no enumeration. Hard13ContactGap dependency rebuilt successfully. Remaining analytic step: compatibility across Hensel choices I_h and identification with gamma13. Finite root existence/uniqueness is not an upper bound on zero blocks and does not exclude any new actual zero. Audit count 109 unique declarations. No new scan or global index bound.

## Compatible split-13 root tower

OCO13Tower.lean: strict PASS 4/4, Lean 4.34.1 exit 0. Hensel representatives of i=5 mod13 agree at common precision; polynomial readout is independent of the lift; roots reduce to the unique canonical residue; higher root residues reduce to lower ones. These give a coherent inverse system (not yet a separately constructed PadicInt object). No bound on zero-block lengths, no new exclusion of actual zero indices. Audit count 113 unique declarations. Next: construct the PadicInt root and derive an independent effective separation estimate, rather than repeat finite digit scans.

## PadicInt construction of split-13 root

OCO13PadicRoot.lean: five audited declarations strict PASS, Lean 4.34.1 exit 0. Constructs tau13 as a Cauchy limit of compatible canonical residues, gamma13=4+48*tau13 in PadicInt 13. For zeroAt(j), n=4+48*j, and h<=n, gamma13 and n have equal reductions modulo 13^h. This is a lower bound on contact depth, not yet exact depth for gamma13 itself. No effective separation or new excluded zero index. Audit count 118. Next mathematical target is an independent effective separation estimate; constructing the root is not its proof.

## Effective separation bridge

OCO13EffectiveBridge.lean: strict PASS 2/2, Lean 4.34.1 exit 0, standard axioms only. For an actual orbital zero on the fixed index gate, the PadicInt norm contact is at most 13^(-n). Any integer polynomial P satisfying P(gamma13)=0 must satisfy 13^n | P(n) at that zero. This supplies a conditional arithmetic bridge, NOT a proof of algebraicity, an effective height bound, or a new zero exclusion. Audit count 120 unique declarations. The global separator remains open.

## Exact analytic contact in PadicInt 13

OCO13ExactAnalytic.lean: strict PASS 7/7, Lean 4.34.1 exit 0. For the actual gate n=4+48*j, projected_full includes the discarded nonunit term E13=(3+2*I)^n*C13, where C13=34*(2-I)^n+(4-I)*(2+I)^n. C13=2 mod13, and I^2+1=0 mod169 with I=5 mod13 implies v13(3+2*I)=1. Thus E13 is not divisible by 13^(n+1). At an actual zero this implies F_I is not divisible by 13^(n+1). The canonical gamma13 residue implies unit contact at each depth; hence at an actual zero gamma13 matches n modulo 13^n but not modulo 13^(n+1). actual_zero_exact_norm proves ||n-gamma13||_13=13^(-n), unconditionally as an implication from zeroAt. This closes the previously missing exact analytic contact bridge, NOT the independent effective separation estimate. No new excluded indices or improved global bound. Audit count 127 unique declarations. No new digit scan.

## Exact leading contact digit and independent-route review

OCO13LeadingDigit.lean: strict PASS 3/3, Lean 4.34.1 exit 0, standard axioms only. For n=4+48*j, C13=2 mod13; I=5+13*r and I^2+1=0 mod169 give r=5 mod13, (3+2*I)/13=11 mod13. Thus E13/13^n=6 mod13. At a hypothetical zero the unique unit-root lift at depth n+1 is j+5*13^n modulo 13^(n+1), giving gamma13=n+6*13^n modulo 13^(n+1). The next digit is fixed, not merely nonzero. No new excluded index or effective separator. Audit count 130.

External review 2026-12-16: Bacik et al., On the p-adic Skolem Problem, STACS 2026, DOI 10.4230/LIPIcs.STACS.2026.8, Lemma 7, Remark 11: conditional on p-adic Schanuel, irrational algebraic zeros of irreducible nonpolynomial exponential polynomials of the indicated form are excluded. Thus searching for an algebraic minimal polynomial of gamma13 is not a generally justified path; applicability to our root would also require verification of the hypotheses and irrationality. Do not treat Schanuel as an axiom. He and Jian, arXiv:2612.20630v1, submitted 2026-12-13, Theorem 1.2, claims an effective noncancellation cutoff for nondegenerate algebraic unit-circle power sums, via arithmetic input from OpenAI's Vojta preprint and proof enumeration. It explicitly gives no numerical cutoff and is not formally verified by its authors. For our even indices n=2*k, the dominant four-term normalized sum D(k) uses bases A^2/65, conjugate, B^2/65, conjugate and coefficients 34,34,4+i,4-i. A bound |D(k)|>2^(-k) on k>=M would imply |65^k D(k)|>(65/2)^k>2*k for k>=1, excluding zeros. It is an independent sufficient route but no usable M has been obtained. Source https://arxiv.org/html/2612.20630v1 . No new prime scan, no Actions, no claim of global solution.

## Exact Mahler coefficient valuations

OCO13Mahler.lean: strict PASS 7/7, Lean 4.34.1 exit 0, standard axioms only. For every integer I with I=5 mod13 and I^2+1=0 mod169, I=70 mod169. With c=34*A^4, d=(4+I)*B^4, a=(A^48-1)/13, b=(B^48-1)/13, their residues modulo13 are 11,9,4,3. For every m>=0, c*a^m+d*b^m is a unit; its six-period residues are 7,6,10,11,9,9. For m>=2 the exact m-th forward difference at j=0 is 13^m*(c*a^m+d*b^m). Hence v13(Delta^m F(0))=m. The counterexample theorem mahler_pattern_not_separator shows any natural r can be an exact zero of F(j)-F(r) while all positive forward differences are unchanged. This is a different function, not an actual zero of the original recurrence. It rules out a proof from higher-difference valuations alone, not the fixed constant and full coefficients of the actual function. No inverse Mahler expansion or independent zero-block bound has been proved; no new excluded index. Next: use the actual constant and linear term in an inverse expansion, not a generic coefficient valuation argument. Audit count 137 unique declarations. No new scans or Actions.
