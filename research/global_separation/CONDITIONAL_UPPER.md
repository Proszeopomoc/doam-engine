# Factor structure, continued fractions and conditional upper bound (2026-12-13)

Research only. The hard instance u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n) is NOT resolved.

## Forced factor structure

Starting from the 5475-digit CRT class in block_hensel_4096.json, the only prime divisors <=1021 shared by r and L are 2,37,173. The additional lifts modulo 37^2 and 173^2 check each Gaussian state return at shift L and solve the unique next digit. After refinement, n has valuations v_2=2, v_37=1, v_173=1 for all candidates. Thus n=25604*m, and gcd(m,L/25604)=1. In particular m is coprime to every prime <=1021. The updated residue has 5478 digits and starts 80552254453844218115.

For each tested exponent prime e, a witness prime q with e|(q-1) and q|(L/25604) is sought such that m^((q-1)/e) is not 1 modulo q. Fermat's theorem then excludes m=x^e, and any perfect power whose exponent is divisible by e. Found witnesses for 51 exponent primes between 2 and 509 (not every prime in that range). E.g. m=2 mod 3 rules out squares; m=4 mod 19 rules out cubes. The full exact witness list is in factor_structure.json. No complete exclusion of prime powers of the cofactor is claimed; an arbitrary cofactor could still be composite or prime.

## Continued-fraction test

For even n use a=(2-i)^n, b=(3+2i)^n, D=34a+(4-i)conj(a). See UPPER_ROUTES.md for the Legendre criterion. For the ratio of the two coordinates of b, choose the larger absolute coordinate as denominator. Scan all consecutive partial quotients corresponding to a preceding convergent denominator q satisfying q^2<=1521*5^n. Let M_n be their maximum. This checks all possible reduced denominators of D, not just its actual direction. A sufficient exclusion criterion for n>=14 is

 (M_n+2)^2*1521*n^2*5^n < 2*13^n.

All 300 tested indices n=52,100,...,14404 satisfy this exact integer inequality; the largest observed next partial quotient was 65762419. Runtime 60.64 seconds on DESKTOP-688UDEC. The scan is finite and these indices were already excluded by the large CRT lower bound. No uniform bound on the partial quotients has been obtained.

## Conditional abc upper bound

Suppose u(n)=0 with n=2k>=2048. Then D*b=-k+i*w with integer w, so

 k^2+w^2=C=13^n norm(D),
 841*65^n <= C <= 1521*65^n.

In particular w != 0, and |w| <=39*65^k. Divide the three positive integers k^2,w^2,C by their common gcd d, where 1<=d<=k^2. The resulting integers a',b',c' are pairwise coprime and a'+b'=c'. We have
 c'>=841*65^n/k^2,
 rad(a'b'c') <= rad(k^2*w^2*C) <= 13*k*|w|*norm(D)
              <= 771147*k*65^k*5^n.
Here rad is the product of distinct prime divisors, and 771147=13*39*1521.

Assume the quantitative abc inequality c'^10 <= A*rad(a'b'c')^11
for every coprime positive triple. This is abc with epsilon=1/10,
with the constant raised to the tenth power. Substitution and
cancellation, using n=2k, give

 (65^9/5^22)^k <= A*771147^11*k^31/841^10.

Since 65^9>8*5^22 and 771147<2^20,
 2^(3k) < A*2^220*k^31.
For k>=1024, 2^220*k^31 <= 2^k: verify the base case and use
 ((k+1)/k)^31 <= (1025/1024)^31 < 2.
Consequently 2^n < A, so n < log_2 A.

An effective constant A would yield upper bound max(2047,ceil(log2(A))).
If A <= 2^R where R is any certified lower bound >2047, this contradicts every potential zero. This condition is NOT established. The qualitative abc conjecture would not by itself supply a usable numerical A. The recent December 7 announcement of effective Diophantine statements has not been used as a proof; public statements without proofs do not justify an unconditional result. Sources: https://onthewire.ai/article/levent-alpoge-says-he-and-an-unnamed-colleague-obtained-the-abc-conjecture-and-m ; related conditional prime-gap approach https://arxiv.org/abs/2607.15510.

## Formal verification and reproducibility

ConditionalUpperCore.lean: five printed theorem axiom sets, Lean 4.35.0 exit 0, no sorryAx; standard axioms only. Includes zero_norm_equation, polynomial/exponential inequality and conditional_abc_bound, which proves 2^(2k)<A under the cleared numerical inequality, and cofactor_not_square. The complete radical estimate, abc assumption, Legendre theorem and 5478-digit concrete CRT certificate are not fully reflected into Lean. No claim to have proved abc.

Run from this directory:
 python factor_structure.py
 python cf_abc.py
 lean -o GlobalSeparation.olean GlobalSeparation.lean
 set LEAN_PATH to this directory
 lean -o UpperRoutesCore.olean UpperRoutesCore.lean
 lean ConditionalUpperCore.lean

JSON reports use exclusive creation: retain/move prior outputs before rerunning. Stable engine and public preprint unchanged.