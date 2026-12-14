# Exact angular Fermat bridge to the original recurrence

## Verified baseline and trust boundary

Original strict Galois audit 183/183 PASS.
Mann arithmetic CI 49366097692 job 151926044595: 7/7 PASS.
New independent angular bridge CI 49368881696 job 151935971006,
source be7d33f347edd0b9ef5f700130b1192644becf68:
EXPLICIT ANGULAR BRIDGE AUDIT: 8/8 PASS.
Only propext, Classical.choice, Quot.sound. No native_decide or
sorryAx in these reports. The previous verified source remains
available at that exact commit.

The subsequent three exact-depth/representative theorems in
AngularFermatBridge.lean, commit 93d0c024d0bd5977a9b635c3f29b2e3e97b5f138,
passed strict CI 49369491484, job 151938136768:
EXPLICIT ANGULAR BRIDGE AUDIT: 11/11 PASS. All three are now
verified with standard axioms only. Explicit seed and Bezout
hypotheses are still part of the final theorem.

Integrated smooth-support CI 49362415766: the original 183/183
audit passed again; the new finite phase data certification
failed because native_decide captured the local Decidable
instance as a free variable. Repair 76423d0559d6541f2a58a6241e881ecf6fe92d90
moves the executable instance to a closed declaration.
New integrated CI 49368966448 pending. No audit rules changed.

## 1. The actual sequence, not a surrogate

u(n)=n+68 Re((8+i)^n)+2 Re((4+i)(-4+7i)^n).
T(r)=u(4+48*r)-(4+48*r).
A=8+i, B=-4+7i.

Let p be odd, e>=1, S>=1, and suppose an integer s satisfies
A^(48*S)=B^(48*S)=s modulo p in the Gaussian ring, as well
as s^(p-1)=1 modulo p. Suppose p^e divides j and
j=r+S*p^e*k for natural r,k. At an actual zero u(4+48*j)=0,
the verified theorem hard_angular_fermat gives

    p^(e+1) | T(r)^(p-1)-4^(p-1)*(1-12*j).

The proof directly imports ArchiveCRTCore.hard_readout and
LiftingCore.lift_powers. It lifts the two shared scalar phase
congruences to modulus p^(e+1), factors that scalar out of the
actual correction, then raises to p-1 and expands to first
order in p^e. It neither introduces a p-adic limit nor divides
by a possibly nonunit scalar. All eight public intermediate
lemmas have been audited.

The mathematical choice of S for every prime p>997 is elementary.
In the split case (p=1 mod4), both components of A,B are units
and A^(p-1)=B^(p-1)=1 modulo p. Take S=p-1, s=1.
In the inert case (p=3 mod4), conjugation is Frobenius, so
A^(p+1)=B^(p+1)=65 modulo p. Take S=p+1, s=65^48.
Both choices give the required common scalar congruence and
Fermat seed, since p does not divide 65. One can instead use
the minimal angular period and its corresponding scalar.
The general prime-to-seed implication has not yet been connected
to the core bridge in Lean, although the previously verified
Galois lemmas provide the needed Frobenius identity.

## 2. Bounded representative and exact depth (strict 11/11 PASS)

For j=p^e*t, set r=p^e*(t mod S), k=t/S.
Then r<S*p^e, p^e divides r, and j=r+S*p^e*k.
Define the ordinary integer F=T(r)^(p-1)-4^(p-1).
If e is the exact valuation of j, the preceding congruence
implies F has exact valuation e, since 12*4^(p-1) is invertible
modulo p^(e+1) for p>3. It also determines the last required
p-adic digit of j:

    F+12*4^(p-1)*j=0 mod p^(e+1).

The three audited theorems scaled_fermat_exact_depth,
hard_angular_small_representative, hard_angular_exact_depth
encode these steps; the last uses an explicit Bezout witness
for invertibility. The formal theorem is not a uniform
valuation bound, and r depends on e.

## 3. Exact replay, no new prime search

verify_angular_bridge.py reads the previous angular_fermat_results.json.
For each previously found class it chooses the least representative
r divisible by p^e in the angular residue class modulo S.
It evaluates the ORIGINAL integer correction by Gaussian and
scalar recurrence arithmetic, checks the exact depth of F,
the recovered digit j modulo p^(e+1), and the lifted shift identity.

All 1061 prime tables, 73247 phase/valuation classes, 73234 at
e=1 and 13 at e=2, replayed successfully. No new prime search,
no fitted thresholds, no global zero exclusion. This third replay
does not invoke the infinite torsion lifts used in earlier code.
The full class tables are unchanged.

## 4. Remaining mathematical gap and priority

We now have a strict finite bridge from the actual recurrence
to an explicit Fermat quotient, not just a numerical diagnostic.
The next formal step is to discharge the angular-period, scalar
Fermat and Bezout premises uniformly for p>997, using the existing
Frobenius lemmas. Separately, an independent quantitative estimate
on the actual F or an independent orbital inequality must exclude
unbounded indices. The bounded representative depends on p and e;
no bound on p, e or the number of large factors follows merely from
the new identity. The known all-moduli obstruction prevents
treating any finite modular table alone as global closure.
Do not claim that a missing mathematical inequality has been proved.
Keep the original audited modules unchanged.

## Reproduction and integrity

From research/global_separation, Python 3.12 with SymPy:
    python verify_angular_bridge.py

Files and SHA256:
- AngularFermatBridge.lean: f9b4b33ec050a1e6085d6d2a132426f3a4b267a6f00adc4a8785e0e8e35766e9
- verify_angular_bridge.py: de2164abec0cf7938544767c4e2b9bbbf7e51f024dde8e144ae68357ac325bc6
- angular_bridge_replay.json: 4c1fc8af4ade91faa8980efeaa51f8a93cf5384c7e82ffb4bea0763a6b396582
- TeichSmoothClosure.lean: 7670274c043c4dd1307d9188337822cf88f7c6defd8c9d2f9fe0592d21c8e9da
