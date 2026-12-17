# Independent generator by full angular base order and high-order support obstruction

2026-12-17. Baseline 64607f1. Specific New Hard recurrence unchanged. No prime interval search, learned model, new CI, or assumed conjecture. First prescribed bound S<=512, then extension S<=2048. These are FULL NORMALIZED BASE angular orders, not orders of the actual phase at j; do not conflate with the earlier phase-order<=10 envelope. Archive only used after generation to compare local caps/contacts and use established index gates and lower threshold.

## Exact order input, no primes on input

A=8+i=UV, B=-4+7i=-U*conj(V), U=2-i,V=3+2i. Norm-one bases a=A^48/65^24,b=B^48/65^24. For p not dividing 2*3*5*13, the joint order S(p) of a,b modulo p (Gaussian ring, split or inert) divides d iff p divides both Im(A^(24d)) and Im(B^(24d)). This follows from a^d=A^(24d)/conj(A)^(24d), analogously for b, and unit denominators.

Write U^(24d)=x+iy,V^(24d)=z+iw. The two imaginary parts are xw+yz and -xw+yz because 24d is even. For odd p coprime to 65, the norm identities prevent x,y (or z,w) from both being 0 mod p. Thus the two conditions hold exactly when both imaginary components vanish, or both real components vanish. Moreover the p-adic divisibility of the gcd of these two combinations is min(v_p(xw),v_p(yz)), since their sum/difference removes only 2. Hence after stripping all powers of 2,3,5,13,
 L_d = strip(gcd(|y|,|w|))*strip(gcd(|x|,|z|)).
The two factors are coprime and equal to the stripped gcd of the two A,B imaginary components; verified by exact integer arithmetic for all d<=2048.

For each d remove from L_d every prime power whose prime divides L_(d/q) for any prime q|d. This uses repeated gcd division, no factoring of the large L_d required. Result E_d has precisely the prime support S(p)=d: a strict divisor s of d divides d/q for at least one q|d. Nonzero L_d required; checked for every d. The resulting integer E_d is a finite p-independent generator of all primes of EXACT prescribed order d, not just a retrospective filter of known primes. Factor E_d only, retain unresolved factors if any. This does not bound d itself.

## Independent generation results

For d=1..512: 419 nontrivial E_d, 1021 distinct primes, largest 1,223,039, largest E_d 101 bits, all factors complete (0 residual). Exact factor reconstruction and independent trial division during cap audit.
For extension d=1..2048: 1599 nontrivial E_d, 3587 distinct primes, largest 52,531,489, max E_d 126 bits, 0 unresolved factors. Full prime trial division certification and replay of minimal angular order for every candidate. Covers split and inert primes together, with no numerical cutoff on p within the specified order interval. No prime interval enumeration. Generator time 34.89 s for 2048 on PC.

## Primary valuation caps without large scalar enumeration

For generated p, let S=d, R=65^24, g=R^S, G=ord_p(g) (may be even for split p), T=S*G. For each r in [0,S) set w_r=Rt^r*D_r where D_r=(Re(CA*Xt^r)+Re(CB*Yt^r))/2, tildes denoting torsion lifts. For an actual zero with e=v_p(j)>=1 and j=r mod S, its normalized equation implies w_r^G=(-1-12j)^G mod p^(e+1). Since p does not divide 12G, exact valuation v_p(w_r^G-(-1)^G)=e. Mod p membership is equivalent to existence of a unique k mod G for phase j=r+Sk. Thus cap for each prime is the maximum exact valuation across only S angular positions, no scan of T=S*G. Use p^2 first, then resolve deeper contacts; abort if a depth cannot be resolved. For every depth>=2 contact independently reconstruct j mod T*p^(e+1) and verify the original Gaussian readout mod p^(e+1), plus a nonzero shifted digit. The 27 deep contacts at S<=2048 all have exact depth 2. No actual natural zero inferred.

Gate tightening: archived j=J mod N, J=149935,N=154700. Let h=gcd(S,N), N'=N/h, h_g=gcd(G,N'). If r=J mod h, the compatibility condition on the scalar exponent is k=k0 mod h_g where k0=((J-r)/h)*(S/h)^(-1) mod N'. The target z=-1/w_r mod p lies in <g> at every raw contact. Compatibility iff z^(G/h_g)=g^(k0*G/h_g). If p divides N (here p=7 or 17), gates exclude p|j directly. Thus no discrete logarithm needed for gate cap. Cross-check all deep reconstructed classes against gate predicate. All older remaining caps for shared small primes are <= new gate caps (older also include further exclusions).

S<=512: 243931 angular positions, raw caps 0/1/2 =484/529/8; gate caps 603/415/3. All 7 archived raw phases in this order interval recovered, 1 additional raw phase p12263 fails gates. S<=2048: 3484977 positions, raw caps 1673/1887/27; gate caps 1911/1670/6. All 17 archived raw phases in the interval recovered; 10 other raw phases not in the 228-chart comparison archive, all fail the index gates. These are not new selected-compatible primes, and not a claim that they were previously unknown to other archive files. Python exact replays PASS, final cap time 14.22 s for 2048.

## New conditional support restriction on ANY hypothetical zero

At an actual zero n=4+48j, archive gives n>=2^37767, hence j>2^37761. Previously established caps v_2(j)=v_3(j)=v_13(j)=0 and v_5(j)=1 used explicitly (replayed from angular_fermat_joint_results.json). Let j_low consist of 5 and all prime powers with full base order <=2048; j_high=j/j_low (all primes of the latter have S(p)>2048). Complete generated support and local caps imply j_low divides J=5*product(p^gate_cap_p). Exact J bit length 23952; hence j_low<2^23952. Therefore

 j_high > 2^(37761-23952) = 2^13809.

So a hypothetical zero necessarily has a prime factor p of j with full normalized angular base order S(p)>2048; the entire high-order component exceeds 2^13809. This is a lower bound on the product of those prime powers, NOT on any individual prime. If all prime factors had S<=2048 (apart from the handled primes), n<2^23958<2^37767, contradiction. Even without gate tightening raw upper bound n<2^27246 suffices. For 512 the corresponding gate upper exponent is 5185 and high component >2^32581. This is an independent restriction by order, not a prime-magnitude cutoff. It does not bound unrestricted large orders, and therefore does not close the original sequence.

## Lean and trust boundary

ContactOrderGenerator.lean initial LEAN_EXIT=0 for four declarations (angular_sum_difference, angular_two_branches, proper_factor_cover, envelope_exclusion), only standard propext, Classical.choice, Quot.sound. Final LEAN_EXIT=0, 7/7 declarations, including high_component_bound, archived_param_lower and concrete_high_component (9.23s). First numerical attempt hit recursion limit on rfl at a large exponent; fixed with explicit rewrite of 2^6=64. Only a harmless exponentiation-threshold warning remains; no sorryAx. The full finite support factorization, torsion/order local cap proof and the inherited compiler-trusted lower bound remain a mathematical/computational bridge, not an end-to-end Lean theorem. No new axioms or native_decide.

Reproduce: python prime_contact_order_generator.py [512 or 2048]; python prime_contact_order_caps.py [512 or 2048]. Four JSON reports in exceptional_primes (default 512 and _2048). The generator uses no archive and creates all candidates from prescribed d; comparison and archived caps are read only later.

Next: find an order bound or a cross-order constraint on high-order prime support itself. Extending an arbitrary finite d interval is not global closure. No defensible percentage or time estimate for solving the remaining theorem.
