# Research queue and chat handoff — 2026-12-16
Canonical branch: research/global-separation. PC: D:\DOAM_ENGINE\research\global_separation. Read this file and MASTER_RESEARCH_PROTOCOL.md at the start of every new chat. Preserve assumptions, do not repeat completed scans, no CI, commit and push explicit files only. Update this queue after each completed task with evidence, paths, commit, blockers and next action.

## Ordered queue
1. DATA: finish existing four-hour hard6 search (PID 396 at creation); inspect witt_long_checkpoint.json, archive results and eligibility/exclusion counts, preserve higher valuations. Do not restart or interrupt. Extend exceptional_primes population and exact p24 data for new cases.
2. ATLAS: consolidate cross_order_prime_atlas controls for orders 1–10, 100 recurrences, distinguish period nonlift from hard6 contact; add comparable quadratic/orbital controls and negative cases.
3. SEQUENCES: derived_prime_sequence; full E and carry subsets E1/E2. Existing exact homogeneous rational tests exclude orders 1–4 for ten-point prefix; order 5 interpolation only. Test affine/nonlinear, Hankel, differences, generating functions, Fibonacci-like relations; freeze predictions before new data. Unknown finite/infinite population.
4. GEOMETRY: exceptional_primes; folded/unfolded XY, intersections, matched pairs, real vs modular angles, compare against matched controls. Test carry branches and shifted triplets: green 263,3659,5387 gaps 3396,1728; orange 34843,38707,40127 gaps 3864,1420; spans 5124,5284; offsets 34580,35048,34740. Similarity descriptive only; no exclusion based on carry.
5. DENSITY: DENSITY_ZETA_HYPOTHESIS.md; gaps, exposure-normalized density, residue classes, restricted Euler product; no asserted relation to Riemann zeros.
6. SYNTHESIS: compare all tracks, search invariants, classification and inverse operators; test on unseen data, report negative results and multiple testing.
7. FORMAL: Lean4 only for established claims; original hard6 global separation remains open between archived bounds. Read BILANS_BADAN_20261215.md and existing certificates before attempting closure.

## Separate chat handoff
Use one chat per queue ID if desired. Starter: Read research/global_separation/RESEARCH_QUEUE.md and MASTER_RESEARCH_PROTOCOL.md in Proszeopomoc/doam-engine branch research/global-separation, then relevant topic files. Continue task [ID] only, inspect current PC state and latest commits, do not change other tracks, save results and update queue. Shared queue is source of truth; avoid simultaneous edits to same files. No task is marked complete without evidence. Current priority DATA; other tasks queued, not automatically running.

## Geoorbital concept hypothesis
See GEOORBITAL_NOVELTY_HYPOTHESIS.md for attribution, novelty hypothesis, falsification criteria, prior-art review and benchmarks. Integrate with GEOMETRY, SYNTHESIS and FORMAL after DATA; no claim of novelty or speed until verified. Existing search unchanged.

## Exceptional-prime priority (2026-12-16)
See exceptional_primes/SPLIT_INERT_EXPOSURE.md. The 7 and 13 December general Skolem drafts are last-resort routes only. Continue exact exceptional-phase structure, exposure-matched controls and deterministic valuation bound; do not assume periodicity or universal inert-only classification. Original scan unchanged.

## Lean audit 2026-12-16
See exceptional_primes/lean_audit_20261216/README.md. 52 checked declarations across three standalone modules, including p^24, CRT conflict and coprimality; generic bridge and all other listed formalizations remain pending. Mathlib import blockage; preserve drafts separately. No global proof.

## Final DATA + FORMAL continuation
Final p140123:42 primes/44 phases, see exceptional_primes/final_population_140123.json. Scan ended. Lean audit now63 checked declarations including CarryLiftComplete.lift_all, which rules out obligatory local termination under its stated premises. Continue finite-fuel bridge and polynomial GCD formalization; no global zero claim. No new scan.

## Polynomial spectral operator
All44 recorded phases on42 primes replayed plus12 controls (22694da). PolynomialContactLogic.lean adds6 checked lemmas (total69); remaining ring Frobenius and degree/phase bijection formalization pending. Next use frozen out-of-sample primes and equal-task benchmark, not another uncontrolled scan. Finiteness remains open.

## Polynomial proof and fixed holdout
See exceptional_primes/POLYNOMIAL_PROOF_HOLDOUT.md. Total84 checked declarations. New inert holdout128 (140143..143287) gives raw degree2 counterexample141539 (both gate-rejected), new green140443 survives archived joint filter. Old checkpoint unchanged; augmented known43 primes45 phases. Next formalize concrete quotient/field/lift/code bridge, seek degree bound stronger than S and eventual constancy. Finiteness open.

## Coefficient signature and single-contact operator
See exceptional_primes/COEFFICIENT_SCALE_SINGLE_CONTACT.md. All182 selected/replay cases agree with D^G=-1 mod p^2; G=ord(R), gcd(S,G)=1, w=0. Matched coefficient controls show dependence on readout, not characteristic polynomial. Total88 Lean declarations. Need stronger degree bound and eventual constancy, still open. No new scan.

## Cross-order drift transfer
See cross_order_prime_atlas/torsion_drift/README.md. 78 known-zero controls,512 phase checks, orders3..10, plus8 constructed globally zero-free controls via general Lean separator. Total94 checked declarations. New Hard exact G-depth replay61/61 does not give global bound. Prior angular Fermat bridge and scalar/cofactor descent already archived; avoid repetition. Global issue remains 13-adic contact bound or rationality / quantitative separation. No new scan.

## OCO synthesis
OCO_RESEARCH_SYNTHESIS.md records scope, matched benchmarks, formal status and conditional algebraic-height separator for n. Algebraicity/height not established; no global closure. No new scan.

2026-12-16: OCO three-route scaffolding and numerical obstruction compiled, 98 declarations. See OCO_THREE_ROUTES.md for exact outstanding obligations. No new scan or global bound.

2026-12-16: exact 13-adic zero depth verified, 99 declarations. Stronger 39/40 target remains open; see OCO_THREE_ROUTES.md.

2026-12-16: exact contact dichotomy and nonzero branch PASS; 101 unique declarations. Strict inequality remains open.

2026-12-16: OCO contact gap 7/8 strict PASS, 105 declarations. Equality n remains open.

2026-12-16: split13 finite isometry and unique root lift PASS 4/4; 109 declarations. Cross-level branch compatibility and effective separation remain open.

2026-12-16: split13 compatible inverse system PASS 4/4; 113 declarations. Effective separation remains open.

2026-12-16: actual PadicInt gamma13 and necessary zero contact PASS 5/5, 118 audited declarations. Effective separation open.

2026-12-16: PadicInt norm and polynomial divisibility bridges PASS 2/2; 120 declarations. Algebraicity/height or alternative independent separation still open.

2026-12-16: exact analytic PadicInt contact PASS 7/7; 127 declarations. Independent global separation remains open.

2026-12-16: exact leading digit gamma13= n+6*13^n mod13^(n+1) at a zero, PASS 3/3, total 130. Independent separator remains open. See OCO_THREE_ROUTES for literature scope.

2026-12-16: Mahler exact valuation and constant-shift obstruction PASS 7/7; 137 declarations. Fixed-coefficient inverse and independent separation open.

2026-12-16: recovered existing inverse Mahler data (65 rows at 13^80), 63 leading residues matched without rerun; new all-order analytic derivation in OCO_INVERSE_REUSE_AUDIT.md (not Lean-certified). Reuse archive, require fixed-constant height/precision bound; no new excluded index or audit count. No Actions.

2026-12-16: fixed-phase height diagnostics: fd627c5 (periods 3,4), 1c6858f (Gaussian rotation and cyclotomic norm). Gaussian coefficient norm bits 108/278 -> 107/275; cyclotomic norm 182/464, at contact 3/5. No useful height budget, new root digits, index exclusions or Lean declarations. PC archive torsion_norm_20261216; see AUDIT.md. Do not extend these Pade orders without a new uniform height/contact argument; independent orbital inequality remains priority. No Actions.

2026-12-16: targeted multiphase scalar audit (2731,67307,101603 only), b4b9160. Recovered all 9 angular W roots by 14759 archived angular-position replays; H counts 1,1,3 match prior archives. Scalar D cubic multiplication matrices give ranks 2,2,0 for C^G+I, equivalent to existing scalar filter, not an independent separator. Product Legendre signs +,-,- and all discriminants square: neither distinguishes 67307 from 101603. At 2731 one nonsquare fails nonmaximal scale gate. No new prime interval scan, no global bound, no new Lean declarations. Next seek independent coupling between actual W roots and scale restriction, or reuse cross-prime conditions; do not infer a universal degree/phase bound from these samples. Code and report in exceptional_primes/multiphase_scalar_*.

2026-12-16: cross-prime OCO compatibility, 91dc03d. Using 45 archived selected e=2 classes on 43 primes (42 final scan + 140443 holdout), exact generalized CRT conflict graph has 102 edges; exhaustive component/branch recurrence gives maximum 23 simultaneous selected classes, maximal product of their prime squares has 737 bits vs naive 1347 bits. Both optima have explicit CRT witnesses (congruences only, not actual zeros). 101603 has j mod37 in {14,1,4}; every branch conflicts with selected e=2 classes at 15467,19463,85027,98347,111667. This strengthens the finite combined envelope but does not bound unknown classes/primes, e=1 factors or unproved higher-depth behavior. No new scan or Lean certification. Code and data cross_prime_oco_compatibility.* on PC and GitHub. Next investigate whether structural constraints can bound unrestricted square-free factors or yield uniform support restriction; avoid repeating finite pair checks.

2026-12-16: combined OCO support projection 916d664. Reuse 20669 classes in 528 positive-cap groups, archived angular_fermat_joint_results and teich_joint_phase_results. For each tested modulus M and compatible residue r, take per-prime maximum allowed exponent from projected archived classes, then maximize exact product over r. Missing small-prime phase tables conservatively unconstrained. 83 moduli tested, best M=3267=27*121, r=1865 maximizes bound (not a necessary residue for a zero). p<=10000 component of j upper envelope 5610 bits vs 6320, independently of large factors under archived necessary caps. With n>=2^37767, j=(n-4)/48>=2^37761, remaining p>10000 component exceeds 2^32151. Not a global upper bound; no new prime scan or Lean certification. Code/report oco_support_projection.* on PC and GitHub. Next investigate a structural bound on remaining large-prime component rather than unlimited finite projection refinement.

2026-12-16: OCO large cofactor structural audit, from 5d0d002. Archived caps imply for p>997, j=p^e*t, t=5 or t>=295. Sparse t=5: reuse 200-digit residual R, exclude e<=55 by size, e=57 by cubic obstruction mod13, e=59 by exact 323 complement checks (zero divisors), hence e>=61, e odd and 3 does not divide e; p in four residue classes modulo30940. Uniform e*t>=295 vs255. 535 archived moduli checked B-smooth; Dirichlet extension proves a nonempty finite bounded-prime fiber cannot bound the rough part even if it is a single prime. No new scan, factorization, Lean certificate or global upper bound. See exceptional_primes/OCO_LARGE_COFACTOR.md and oco_large_cofactor.*; next seek joint large-prime Frobenius cofactor or independent norm separator, not more finite projection.

2026-12-16: OCO cross-prime Frobenius collapse, from 914d8d5. For j=s*R and p^e||R, T_p actual orbit order of A^(48s),B^(48s), if R/p^e is +/-1 or +/-p mod T_p then p divides one of four fixed F_{delta,epsilon}(s) integers (radical only). s=5: exact Gaussian/scalar agreement, rough branch bits 732/723/1416/1436, all six gcds 1, LCM4306 bits. All-collapsed rough part with valuation cap8 excluded; positive-only cap25 excluded. Squarefree noncollapsed part >2^33453, cap2 >2^29147, cap8 >2^3313. Two-prime squarefree branch with one collapsed: other >2^36322. New conditional structural restriction, no universal collapse or global bound, no new scan, factorization, Lean or Actions. See exceptional_primes/OCO_CROSS_FROBENIUS.md and oco_cross_frobenius.*. Next seek independent coupling of the noncollapsed phase residues.

2026-12-16: OCO inverse-power CRT, from 0ecf1c3. Reuse ConcreteArchiveNative r,M via archive_class and existing 664-bit sparse residual N. For j=5*p^e, p^e=c mod K=M/240; Euler witnesses exclude 2,3,5,13 as divisors of e. Odd exponent inversion mod2^664 reconstructs p exactly since p|N. Range e<=65536: 49405 Euler exclusions,16131 reconstructed,6712 out of range,9419 nondivisors,0 survive, 4.592s main loop. Thus e>=65537. v2(c+1)=4 gives p=15 mod32, order(-p) mod2^4092=2^4088; prior torsion norm bound e<2^1330 implies at most one exponent for each possible prime factor of N across entire range. General s=5*h, R=p^e*q^f coupling q^f=c*(h*p^e)^(-1) mod K regardless of collapse; no absolute q bound. See exceptional_primes/OCO_SPARSE_CRT_INVERSE.md and oco_sparse_crt_inverse.*. No new prime scan, factorization, Lean, Actions or global upper bound; sparse residual remains unfactored. Next seek independent size control for noncollapsed support.

2026-12-16: user-requested Lean checkpoint from 1d839b9. Five modules PASS Lean4.34.1, 39 audited declarations (21 standard-only,18 native-dependent), no sorryAx. OCOCheckpointCore + OCOPowerArithmetic verify modular inverse and odd-unit period; OCOSparseFinite independently checks all 32768 odd exponents below65537; OCOArchiveAdapter binds actual archive r,M and derives e odd and e>=65537 from archive congruence, p>997 odd and p|residual. OCOCheckpointNumbers verifies four Gaussian branch factor products, six gcds,4306-bit envelope, cap8/25, conditional et>=295 and projection-bound bit length5610. Prior ConcreteArchiveNative.olean incompatible header, inherited hard-zero CRT and Frobenius divisor premise not rebuilt; projection completeness, general descent, LTE uniqueness/Euler restrictions and global separator remain pending. See exceptional_primes/lean_audit_20261216/OCO_CHECKPOINT_20261216.md and logs. No new scan, factorization or Actions. Resume noncollapsed support only after this checkpoint.

2026-12-16: OCO direct exponent reconstruction, from e24f29a. For j=5*h*p^e, fixed h and prime 997<p<2^1363, archived CRT p^e=c/h modK plus prior torsion bound e<4*p^2 gives unique possible exponent by 2-adic digit lifting, without Frobenius collapse. Five positive constructed controls PASS (max1363-bit base,2727-bit exponent,4091-bit precision); one full-CRT negative PASS. Sparse p|664-bit N: four synthetic roundtrip controls PASS; FLINT factor_smooth24 and Pollard p-1 B1=1e6 gcd1 found no new factors; no actual prime divisor tested, sparse branch open. Lean OCOExponentBudget 3/3 standard-only PASS, no sorryAx; exact LTE order/digit-lift correctness not yet integrated. See exceptional_primes/OCO_DIRECT_EXPONENT.md and oco_general_exponent.*, oco_sparse_dlog.*. No new prime interval scan, Actions or global exclusion. Next independent size control of noncollapsed support, not another exponent scan.

2026-12-16: prioritize original hard6 before any general solver. MIT Sutherland final audit of Alpoge 41 statements (including rational ABC) reports 448 target and 50 closure checks PASS; source https://math.mit.edu/~drew/alpoge-anon-claude/. Reuse UpperTightCore radical gap R^699<c^619, c>=4^n. External rational ABC m=7, epsilon1/8, K=2^T, T=2^(2^174), gives c^8<=K^8 R^9 -> c^21<K^5592 -> 7n<932T -> n<134T. Dramatically smaller than prior Htight but far above lower 2^37767. Lean ConcreteAlpogeUpper 7/7 and ConcreteAlpogeBridge 2/2 strict PASS; actual recurrence linked under explicit ABC8 and RadicalLaws premises; external proof not imported. No scans, no general solver work, no global closure. See CONCRETE_ALPOGE_UPPER_20261216.md. Continue concrete 13-adic separator or genuinely smaller upper bound.

2026-12-16: original hard6 direct ABC logarithmic cutoff, from 253674b. Inspect independently audited external Alpoge proof closure: LogRadicalBoundAbove, uniformPrimeVanishing_of_lifting_inputs, depthSuccLeSucc / DepthCondition_2, arithmeticInProof_7. Existing R^699<c^619 implies R^9<c^8; choose j=9, d=2^34+1. For m>=2^(d^2), exact growth <=m^K with K=760*(85*d+94)*530=588204361193893200. External direct cutoff <=2^E, E=1166410236313396069504678092037548898177756692480000<2^170, 20*E<2^174, hence hypothetical zero n<2^E (under external specialization). New local ConcreteDirectABC 9/9 PASS, standard-only axioms, no native_decide/sorryAx; external cutoff and integerized threshold premises not imported. No new scan or 13-adic separator; still enormous gap above 2^37767. Direct general Skolem bound worse. See CONCRETE_DIRECT_ABC_20261216.md. Do not iterate superficial constant tuning or generalize solver; next independent concrete separator required.

2026-12-16: owner chooses route 2 first; THREE_OPEN_CLOSURE_ROUTES.md records effective p-adic approximation, local-global joint contact (active), arithmetic height. From e216f2e: define Gamma in Z5 x Z13 via inverse-limit CRT. At hypothetical zero, n=4 mod20 and n=136 mod156. Local correction quotient E5/5^(n+1)=3 mod5; E13/13^n=110 mod169, unit derivative66, gamma13-n=58*13^n mod13^(n+2). Normalize joint contact q=(Gamma-n)/65^n mod4225: 11q=15 mod25, 92q=58 mod169, unique q=1540=45+23*65. Conditional base65 digits45,23 (least significant first). Three predetermined gate controls pass projection and slopes at both primes; not zero searches. Mathematical joint gap H=min(v5,v13): nonzero H<=n/2+1, zero H=n (common divisibility and real size); no independent exclusion of H=n. Lean Joint65ContactDigits 9/9 PASS standard-only, no native_decide/sorryAx; actual analytic second-digit bridge and gap not fully formalized. See JOINT65_CONTACT_DIGITS.md, joint65_contact_digits.py/report/log. No new scan, no Actions. Next independent restriction on the synchronized block or mixed height inequality; not longer digit scans.

2026-12-16: OCO_TRIG_ARCHIVE.md reuses final 44 contacts; exact triple-angle identity, no equality to +/-1, triple prime not closest to 1. No new scan. Need independent W,K bridge; no Lean or global exclusion.

2026-12-16: OCO_OPERATOR_STRUCTURE.md, five core Lean proofs PASS on extensional root predicate; actual polynomial inversion specialization remains open. No new scan.

2026-12-16: OCO_INVERSE_READOUT.md, inverse W fails 44/44, K passes17/44; Lean integer reflection identities 4/4 PASS. No universal exclusion.

2026-12-16: OCO_INVERSE_LIFT.md, same-residue uniqueness Lean 3/3 PASS; all 44 inverse readouts have distinct residues; generic counterexample rules out Frobenius-only argument. No scan or global exclusion.

2026-12-16: OCO_REFLECTION_NORM.md, two-circle elimination quartic Lean 2/2 PASS; fixed-x canonical reflected lift fails 44/44, not independent or universal. No scan.

2026-12-16: OCO_QUARTIC_REGULAR.md: 44/44 regular, all relaxed quartic lifts exist; Lean 3/3 PASS. No singularity explanation or global exclusion. Next independent cyclic constraint, not more fixed archive transformations.

2026-12-16: OCO_COMMON_PHASE.md, exact cyclic reconstruction and uniqueness Lean 2/2 PASS. Equivalent to existing OCO parametrization, no new exclusion. Need independent cross-prime or index constraint.

2026-12-16: JOINT65_INDEX_SPACING.md: two hypothetical zeros m>n imply m-n>=1540*65^n; Lean integer core PASS. Conditional ABC upper + archive lower imply at most one zero; not nonexistence. No scan.

2026-12-17: OCO relative vectors: replay 44 archived phases on 42 primes using coefficient-weighted torsion lifts modulo p^2. All satisfy norm and center identities; S,D both nonzero mod p in 44/44. No matched controls yet, no universal separator. These are angular torsion vectors, not real orbital positions. OCORelativeVectors.lean 3/3 standard axioms PASS, actual unreflected one-step matrix (-25,-60;60,-25); not the torsion phase step. Python report exceptional_primes/oco_relative_vectors_report.json. Next compare matched ordinary phases before interpreting. No new prime scan or CI.

2026-12-17: relative vector matched scalar-compatible controls, same 42 archived primes: 102031 ordinary angular phases, S=0 in 0, D=0 in 1, both nonzero in 102030; targets 44/44 both nonzero. At 101603 all 4295 controls and 3 targets both nonzero. Python PASS 3.75s; no new Lean theorem, no separator. Reject nonzero S,D as standalone discriminating filter. Next investigate second-digit relative-vector defect conditioned on scalar compatibility, not another prime scan. Report exceptional_primes/oco_relative_controls_report.json.

2026-12-17: three vector conditions A=scalar K, B=F_S=0, C=F_D=0, 432834 archived angular positions, 44 targets all 100; ordinary 000:330751,001:4,010:4,100:102030,101:1; other bins zero. No new prime scan. No observed B&C, not universal proof; no target discriminator. OCOThreeVectorLogic 2/2 strict PASS: conditional exclusion given not B&C and exact norm defect identity. Next use constant norm N=norm(CA)*norm(CB) and Fermat defect to derive B&C implies F_N=0 mod p, test N at archived primes. Python 7.37s, Lean 3.54s.

2026-12-17: targeted symmetry replay p5387,101603,137363. p5387 target r132 has equal squared center distance and reflected D at r327 mod p, not equal center distance mod p^2; ordinary aligned r5 self-reflected mod p. p137363 ordinary defect exception r1757, target10620; neither has another equal center or reflected phase mod p. All three p101603 targets have unique center mod p and no reflected phase. Equal center distance is not equal center position. No common symmetry established. Report exceptional_primes/oco_exception_symmetry_report.json. No new Lean theorem, no new prime scan.

2026-12-17: OCOThreeTangencies.lean 3/3 strict PASS 3.56s. Heron polynomial and Gram identity for pairwise external tangency, uniqueness of integer radii. General geometry only; no third center or radius forced by recurrence. Relative phase Z1*conj(Z2) is a direction, not automatically a third circle. Next derive actual center/radius bridge or reject as auxiliary construction. No new prime scan.

2026-12-17: OCOTangentBridge.lean 3/3 strict PASS 3.52s. Centers O,P,P+Q give triangle sides 34R,sqrt(17)R,L; pairwise tangent radii uniquely reconstructed as half triangle sums/differences, positive for strict triangle. Gram reduces to 4 cross(P,Q)^2, already known. Auxiliary tangent circles exist for every nondegenerate triangle, hence no independent zero constraint. Real square-root specialization explained mathematically, not formalized in this integer module. Reject free reconstructed radii as separator; require independently prescribed third radius or center.

2026-12-17: OCOAnchoredTangency.lean 2/2 strict PASS 3.89s. Fixed independent radii, centers (0,0),(a,0), third center satisfies x²+y²=b²,(x-a)²+y²=c². Integer elimination 2ax=a²+b²-c² and any two solutions x=u,y=±v for a!=0. Generic geometry; rational/real extension not formalized; no proof recurrence zero forces tangencies. Next derive prescribed third trajectory from original recurrence or reject auxiliary model. No prime scan.

2026-12-17: OCOAxisTangency.lean 2/2 strict PASS 3.61s. For k>0, x+z=-k iff (x+z)^2=k² and x+z<0. Circle centered W=(-k,t), radius k, unique axis contact (0,t) (integer algebra). Exact reformulation of zero using archived hard_even, not an independent separator; hard_even not imported in this module. No third pairwise circle tangency forced. Next seek independent bound on axis contact using actual shared-index rotations, not further equivalent geometry.

2026-12-17: OCOAxisDynamics.lean 3/3 strict PASS 3.48s. Exact even-step matrices (63,-16;16,63),(-33,56;-56,-33), norm scaling4225, axis defect update. Python 129 states k0..128, norms verified, first even terms match archived recurrence. This is a detailed replay of known dynamics, not new lower bound or new prime scan. Report exceptional_primes/oco_axis_dynamics_report.json. Normalized radii 34,sqrt17, axis circle k/65^k. Next inspect synchronized relative phase and axis defect on existing gate/archived phases; avoid redundant scans.

2026-12-17: oco_axis_relative_replay.py reads existing 129 states, verifies relative even-step matrix (-2975,3000;-3000,-2975), norm and center identities. 10 sign crossings, minimum normalized absolute axis defect at k69 =0.15009586289638607. Finite ungated sample, not a bound; relative matrix is square of previously certified one-step matrix. No new Lean declaration or prime scan. Report exceptional_primes/oco_axis_relative_replay.json.
