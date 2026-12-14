# Teichmuller / joint modular phase audit - explicit certificate ledger

Scope: New Hard order-6, on the research/global-separation branch.
No global nonvanishing or irrationality proof is claimed.
This ledger distinguishes local certificates, conditional deductions and Lean audit status.

## 1. Definitions and assumptions

    A = 8+i, B = -4+7i
    u(n) = n + 68 Re(A^n) + 2 Re((4+i) B^n)
    n = 4+48j, j a positive integer at a hypothetical zero
    e_p = v_p(j)

Precisely: e_p=0 means p does not divide j; e_p<=1 means p^2
does not divide j; e_p<=2 means p^3 does not divide j.
An allowed exponent is NOT an assertion that it is attained.
The tests for p=263 are exceptional only within the tested list,
not a statement about all primes.

Necessary gates used in the joint calculation:

| Gate | Origin |
|---|---|
| j = 435 mod 1300 | j = 175 mod 260 and j = 10 mod 25 |
| j = 2 mod 7 | n = 100 mod 336 |
| j = 12 mod 17 | n = 2 mod 17 |
| e_2 = 0, e_5 = 1, e_13 = 0 | previous gates / factor-5 result |

See [PROOF_STATUS.md](PROOF_STATUS.md) and
[GaloisTraceCandidate.lean](GaloisTraceCandidate.lean) for the source
of these conditions. Combined gates are ordinary CRT consequences;
not every combined statement is yet audited end-to-end in Lean.

## 2. Exact finite phase procedure

For each tested p (except 2,5,13) and k>=1, set step=48*p^k,
m=p^k (m=3^(k+1) for p=3), q=p-1 for p=1 mod 4 and q=p^2-1
for p=3 mod 4, and P=q/gcd(q,48).

Check A^(step*P)=B^(step*P)=1 modulo m and m divides step*P.
Then u(4+step*t) modulo m depends only on t modulo P. Check
EVERY t=0,...,P-1; if all residues are nonzero then p^k cannot
divide j at any actual zero. This uses the original recurrence,
not an unproved higher-precision Frobenius identity.
The two computational representations are Gaussian arithmetic and
quadratic quotient / scalar recurrence arithmetic.

## 3. Complete exceptional-prime certificate

| k | m | step | P | Zero phase t modulo P |
|---:|---:|---:|---:|---|
| 1 | 263 | 12624 | 1441 | 52, 72, 245, 258 |
| 2 | 69169 | 3320112 | 1441 | 1031 |
| 3 | 18191447 | 873189456 | 1441 | none |

Thus 263^3 cannot divide j. If 263^2 divides j at a zero,
j must lie in the class 71313239 modulo 99672529.
That is a necessary class, not an actual zero.
Candidate Lean declarations teich_no_cube_263 and
teich_263_cube_excluded use teich_phase_certificate and kernel
decisions. Compilation and explicit axiom audit are pending.

## 4. Joint phase elimination

For a phase t=r modulo P at p^k, the necessary parameter class
is j=p^k*r modulo p^k*P. Two classes x mod m and y mod n
are compatible exactly when gcd(m,n) divides x-y.
A class can also force a forbidden prime power or force another
prime power with no compatible remaining phase. Delete only
such classes, then lower the exponent cap when all classes
for that power have disappeared. Each deletion preserves any
hypothetical actual zero by induction over rounds.

| Stage | e=0 | max e=1 | max e=2 | Total primes |
|---|---:|---:|---:|---:|
| Independent phase tables | 80 | 84 | 1 | 165 |
| Joint phase propagation | 118 | 46 | 1 | 165 |

1,504,962 pairwise comparisons of exact readouts, i.e.
3,009,924 readouts in two arithmetic representations.
Joint elimination: 869+2=871 phase deletions, 343 survivors.
Each removal has an explicit machine-readable witness in the
joint JSON. Independent JavaScript replay from the GitHub JSON
at commit 6bd4f252 checked 1,504,962 Gaussian phase readouts,
the period identities, all 871 elimination witnesses, surviving
tables and the product bound. No mismatches.
This replay checks the data and implications, not the full
Lean theorem or the archived lower certificate premises.

## 5. Conditional finite-support conclusion

If every prime divisor of j is <=997, then j is bounded by the
product of the primes to their explicit caps (including 5 once).
Using the final caps, n<=N=4+48*product(p^cap_p).

Exact N:

    17193877407816282797284433371119055072538327810925844632807469432033287825503912933466775449730731981715235429536009290542609690644

N has 433 bits. The initial (pre-propagation) cap was 743 bits.

The archived lower constant is L=r+256*M in
[ConcreteArchiveNative.lean](ConcreteArchiveNative.lean).
Direct parsing of r,M and lower_exact reproduced the same integer:
11370 decimal digits, 37768 bits.
The exact verified arithmetic comparison is N < 2^37767 <= L < 2^37768.
The archived theorem no_zero_below uses concrete premises checked
with native_decide (compiler-trusted), not the standard-axiom-only
audit. Subject to that certificate and the necessary gates, no
zero can have 997-smooth parameter j. No upper bound for arbitrary
prime supports follows. No new lower bound on all indices is claimed.

## 6. Complete prime-cap table

The three exceptional gate primes are listed explicitly. For all
other rows, see the complete phase tables and witnesses in the JSON.

| p | Initial cap | Joint cap |
|---:|---:|---:|
| 2 | 0 | 0 |
| 3 | 0 | 0 |
| 5 | 1 | 1 |
| 7 | 0 | 0 |
| 11 | 0 | 0 |
| 13 | 0 | 0 |
| 17 | 0 | 0 |
| 19 | 1 | 0 |
| 23 | 0 | 0 |
| 29 | 0 | 0 |
| 31 | 1 | 0 |
| 37 | 0 | 0 |
| 41 | 0 | 0 |
| 43 | 1 | 0 |
| 47 | 0 | 0 |
| 53 | 0 | 0 |
| 59 | 1 | 1 |
| 61 | 0 | 0 |
| 67 | 1 | 0 |
| 71 | 0 | 0 |
| 73 | 0 | 0 |
| 79 | 0 | 0 |
| 83 | 1 | 0 |
| 89 | 0 | 0 |
| 97 | 0 | 0 |
| 101 | 0 | 0 |
| 103 | 1 | 0 |
| 107 | 1 | 1 |
| 109 | 0 | 0 |
| 113 | 0 | 0 |
| 127 | 1 | 1 |
| 131 | 1 | 0 |
| 137 | 0 | 0 |
| 139 | 1 | 0 |
| 149 | 1 | 1 |
| 151 | 1 | 0 |
| 157 | 1 | 0 |
| 163 | 1 | 1 |
| 167 | 1 | 1 |
| 173 | 0 | 0 |
| 179 | 1 | 1 |
| 181 | 0 | 0 |
| 191 | 1 | 0 |
| 193 | 0 | 0 |
| 197 | 0 | 0 |
| 199 | 1 | 0 |
| 211 | 1 | 0 |
| 223 | 1 | 0 |
| 227 | 1 | 1 |
| 229 | 0 | 0 |
| 233 | 0 | 0 |
| 239 | 1 | 0 |
| 241 | 0 | 0 |
| 251 | 1 | 0 |
| 257 | 0 | 0 |
| 263 | 2 | 2 |
| 269 | 0 | 0 |
| 271 | 1 | 0 |
| 277 | 0 | 0 |
| 281 | 0 | 0 |
| 283 | 1 | 1 |
| 293 | 0 | 0 |
| 307 | 1 | 0 |
| 311 | 1 | 0 |
| 313 | 0 | 0 |
| 317 | 0 | 0 |
| 331 | 1 | 1 |
| 337 | 0 | 0 |
| 347 | 1 | 1 |
| 349 | 0 | 0 |
| 353 | 0 | 0 |
| 359 | 1 | 1 |
| 367 | 1 | 1 |
| 373 | 0 | 0 |
| 379 | 1 | 0 |
| 383 | 1 | 1 |
| 389 | 0 | 0 |
| 397 | 0 | 0 |
| 401 | 0 | 0 |
| 409 | 0 | 0 |
| 419 | 1 | 1 |
| 421 | 0 | 0 |
| 431 | 1 | 0 |
| 433 | 0 | 0 |
| 439 | 1 | 1 |
| 443 | 1 | 1 |
| 449 | 0 | 0 |
| 457 | 0 | 0 |
| 461 | 1 | 0 |
| 463 | 1 | 1 |
| 467 | 1 | 0 |
| 479 | 1 | 0 |
| 487 | 1 | 1 |
| 491 | 1 | 0 |
| 499 | 1 | 1 |
| 503 | 1 | 0 |
| 509 | 0 | 0 |
| 521 | 0 | 0 |
| 523 | 1 | 1 |
| 541 | 0 | 0 |
| 547 | 1 | 0 |
| 557 | 0 | 0 |
| 563 | 1 | 1 |
| 569 | 0 | 0 |
| 571 | 1 | 1 |
| 577 | 0 | 0 |
| 587 | 1 | 1 |
| 593 | 0 | 0 |
| 599 | 1 | 0 |
| 601 | 0 | 0 |
| 607 | 1 | 1 |
| 613 | 0 | 0 |
| 617 | 0 | 0 |
| 619 | 1 | 1 |
| 631 | 1 | 1 |
| 641 | 1 | 0 |
| 643 | 1 | 1 |
| 647 | 1 | 0 |
| 653 | 0 | 0 |
| 659 | 1 | 0 |
| 661 | 0 | 0 |
| 673 | 0 | 0 |
| 677 | 0 | 0 |
| 683 | 1 | 1 |
| 691 | 1 | 1 |
| 701 | 0 | 0 |
| 709 | 0 | 0 |
| 719 | 1 | 1 |
| 727 | 0 | 0 |
| 733 | 0 | 0 |
| 739 | 1 | 1 |
| 743 | 1 | 1 |
| 751 | 1 | 0 |
| 757 | 0 | 0 |
| 761 | 1 | 0 |
| 769 | 0 | 0 |
| 773 | 1 | 1 |
| 787 | 1 | 1 |
| 797 | 0 | 0 |
| 809 | 0 | 0 |
| 811 | 1 | 0 |
| 821 | 1 | 0 |
| 823 | 1 | 1 |
| 827 | 1 | 1 |
| 829 | 0 | 0 |
| 839 | 1 | 1 |
| 853 | 0 | 0 |
| 857 | 0 | 0 |
| 859 | 1 | 1 |
| 863 | 1 | 1 |
| 877 | 0 | 0 |
| 881 | 0 | 0 |
| 883 | 1 | 0 |
| 887 | 1 | 1 |
| 907 | 1 | 1 |
| 911 | 0 | 0 |
| 919 | 1 | 0 |
| 929 | 0 | 0 |
| 937 | 0 | 0 |
| 941 | 0 | 0 |
| 947 | 1 | 1 |
| 953 | 1 | 0 |
| 967 | 1 | 1 |
| 971 | 0 | 0 |
| 977 | 0 | 0 |
| 983 | 1 | 1 |
| 991 | 0 | 0 |
| 997 | 1 | 1 |

## 7. Reproduction and integrity

From research/global_separation, with Python 3.12:

    python teich_smooth_support.py --limit 997 --output teich_smooth_support_results.json
    python teich_joint_phase.py

| File | SHA256 |
|---|---|
| [teich_smooth_support.py](teich_smooth_support.py) | c1a04a045e28274743c43aa54eec5b38a76d70d57198cc678267def8cebd2399 |
| [teich_smooth_support_results.json](teich_smooth_support_results.json) | cd28e769447b24d394c9f6059028f3d2293767480ebc495536f6df477a9245be |
| [teich_joint_phase.py](teich_joint_phase.py) | 92f0afdda65298a8508a2d1b1cc04f234768b72f9f00b9dcd0f3fc6e06012504 |
| [teich_joint_phase_results.json](teich_joint_phase_results.json) | 8923c4a9e35c66e1ab84c22855f27969e2409fb6493716491f0a1011eb6bb3fb |
| [ConcreteArchiveNative.lean](ConcreteArchiveNative.lean) | 53868a483dfb0319f41e67853e6c0263801429c1d17182a8f737025b3e48a084 |
| [GaloisTraceCandidate.lean](GaloisTraceCandidate.lean) | 70ded0b0e9891797528b6b77a635ac940a757fd2894d35a6e09e77f4b88087e0 |

## 8. Lean verification status at this checkpoint

- Last complete standard-axiom audit: 176/176 PASS (run 49341382431,
  job 151837306066, source commit 6032bccfa2d72d465da4d0323c02d1d603eeda87).
  One theorem is axiom-free; the others use only propext, Classical.choice,
  Quot.sound. No sorryAx in the audited reports. Earlier baseline: 156/156.
- Five existing teich_* lemmas reported only standard axioms in run
  49339236134, but the complete run failed on two descent cast proofs.
- Repair 6032bccfa2d72d465da4d0323c02d1d603eeda87: run 49341382431
  completed successfully. Both descent cast proofs now pass.
  No relaxation of audit criteria.
- Two additional candidate theorems explicitly exclude 263^3.
  Their new full audit is run 49344227820, at commit
  399fadcb3182cfb0acafb54c6bbdc238c4330c68, pending at this checkpoint.
- All 165 prime caps, joint propagation and the entire analytic
  Teichmuller/norm construction are not yet fully formalized in Lean.
- Neither full irrationality nor global nonvanishing has been proved.

Workflow: [strict Galois audit](../../.github/workflows/galois-bridge.yml).


## Publication example and explicit bit budgets

See [TEICH_PUBLICATION_NOTE.md](TEICH_PUBLICATION_NOTE.md).
The 1441 -> 4 -> 1 -> 0 count at p=263 is a sequence of
local phase counts with changing coordinate t=j/263^k.
The sole square phase 1031 maps to first-level phase 245.
The exact bit lengths for j and n, respectively, are 737/743
before propagation and 428/433 after propagation.
Five new candidate Lean lemmas encode the explicit products,
conditional index bounds and the phase coordinate link.
Their complete formal audit is pending. The full formal
derivation of j dividing the joint product remains open.


## Verified cube exclusion (subsequent audit)

Run 49344227820 completed with 178/178 PASS. Both explicit
263 cube theorems use only standard Lean axioms. The subsequent
183-theorem bit-budget audit, run 49347165598, remains pending
at this checkpoint. The complete prime-cap formalization is open.
