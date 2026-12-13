# Expanding axis: radial growth and joint projections (2026-12-13)

## Continuous geometry of the hard instance

Use the even-index extension W(t) = R(t) exp(i alpha t)
[34 + (4-i) exp(i (gamma-alpha)t)], where R(t)=65^(t/2),
alpha=atan(1/8), gamma=atan(7/4). This agrees exactly with W_n
at even integer indices. Each basic spiral has constant angular
velocity and exponentially growing tangential speed R(t)*omega.
The logarithmic radial growth rate is log(65)/2.

Let b=sqrt(17), delta=gamma-alpha and theta(t)=arg W(t)
with a continuous choice of argument. Then
theta'=alpha+delta Re(C/(34+C)), C=(4-i) exp(i delta t).
The extrema are (34 alpha-b gamma)/(34-b) and
(34 alpha+b gamma)/(34+b), approximately -0.0036146693
and 0.2246442041 radians/index. Thus the combined phase is NOT
monotone; radial expansion does not eliminate the earlier stalls.
If u(n)=0 then W_n=-k+iw, n=2k,
|cos(theta(n))|=k/|W_n|<=k/(29*65^k).
This shrinking angular window is necessary, not sufficient.
Density of the torus orbit rules out a fixed positive angular
separation. No quantitative bound adequate for all n follows
solely from the growth and angular velocities.

## New joint axis restriction

At n=2k, write W=D V^n, D=34 U^n+(4-i)conj(U)^n,
U=2-i, V=3+2i. P=5^n, Q=13^n.
I^2=-1 mod P, I=2 mod 5, annihilates U mod 5.
J^2=-1 mod Q, J=5 mod 13, annihilates V mod 13.
Their Hensel branches are fixed.
At a zero, W=-k+iw. Projection i->J gives w=-kJ mod Q.
Projection i->I gives W=E mod P, where
E=(4-I)*((2+I)*(3+2I))^n mod P,
hence w=-I(k+E) mod P.
CRT determines a single residue r mod M=P*Q=65^n.

For all n>=4 even, 2*39*65^(n/2)<65^n:
the centered representative is the only possible imaginary
coordinate within the exact interval |w|<=39*65^(n/2).
Thus |centered(r,M)|>39*65^(n/2) excludes a zero at n.
This is stronger than the previous one-prime necessary condition.
Relative interval width shrinks from
78*(sqrt(5/13))^n to 78*(1/sqrt(65))^n.
These are interval lengths, NOT probabilities for the actual
deterministic residues. No uniform distribution of these
residues has been proved.

Generalization: for z=UV and w'=e U conj(V), conjugate the second
coefficient d if necessary. A=N(U), B=N(V), coprime odd.
In the U branch replace E by phi(conj(d)) *
phi(conj(e)*conj(U)*V)^n mod A^n.
V branch unchanged. CRT modulus (AB)^n and bound 12*(AB)^(n/2).
All 11 fixed pairs meet the arithmetic hypotheses.

## Tests

expanding_axis.py, expanding_axis_results.json, Python 3.12
on DESKTOP-688UDEC:
- hard n=4 mod 48 up to 10000: old excluded 208/209,
  new excluded 209/209, no survivors.
- 2270 unresolved benchmark sequences, even n=2..128:
  old excluded 136389/145280, new excluded 145018/145280,
  8629 additional index exclusions, 262 survivors,
  145280 unique intervals.
- 3/3 positive actual-zero controls retained.
- Python elapsed 24.9768077 seconds.
The test calculates full values as an independent control.
All indices excluded are finite; no new entire sequence
has been certified zero-free. The old CRT lower bound already
excluded the hard sample. Cost is O(n) bits for the modulus,
not O(log n), so astronomical n cannot be evaluated this way.

## Formal verification

CriticalAxisCore.lean was accepted by GitHub Actions run 49143156844,
all five printed axiom reports restricted to standard Lean axioms.
ExpandingAxisCore.lean on PC Lean 4.35.0:
LEAN_EXIT=0, runtime 3.33 seconds.
affine_axis, projection_mul, joint_divisibility:
[propext, Classical.choice, Quot.sound]
expansion_gap: [propext, Quot.sound].
No sorryAx. Generic modular algebra and growth comparison
are checked. Full Hensel lift and linkage to hard recurrence
are not yet formalized. CI includes the new standalone core.

Next target is a deterministic shrinking-target separation theorem,
or an effective lower bound on the joint centered residue, on the
existing CRT progression. Mere expansion, small window measure,
or observed frequency does not imply absence of exceptional hits.
No change to the stable engine or published paper.
