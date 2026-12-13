# Rational circle: exact 3-4-5 rotation and chord separation

For the even-index hard instance, A=8+i, B=4+7i and
q=B/A=(3+4i)/5=(2+i)/(2-i). Here n is the original integer
exponent, not the half-index k. The relative rotation has
exact rational coordinates, obtained by multiplication by
(3+4i)/5, or by integer powering followed by division by 5^n.

Put z=(2+i)^n, N(z)=5^n. Then q^n=z^2/N(z).
For any nonzero Gaussian integer c let T=c^2/N(c), a rational
point on the unit circle. The squared chord has the exact identity
 |q^n-T|^2=4*cross(z,c)^2/(5^n*N(c)),
where cross(z,c)=Re(z)*Im(c)-Im(z)*Re(c).
Lean checks the integer identity with denominators cleared.

For n>=1, Re(z)=2*Im(z) mod5 and Im(z) !=0 mod5.
This follows by induction from multiplication by 2+i.
Thus cross(z,c) cannot vanish when Re(c)-2*Im(c) !=0 mod5.
For these targets,
 |q^n-T| >= 2/(sqrt(5^n*N(c))).
In particular c=1 gives |q^n-1|>=2/5^(n/2).
Since multiplication by q^m is an isometry,
 |q^(m+h)-q^m|>=2/5^(h/2) for h>=1, m>=0.
The real-valued chord inequalities follow by division and
nonnegative square roots from the checked integer inequalities.
No floating-point evaluation is used in their derivation.

This is an effective lower bound for relative-phase separation
at fixed targets (and pairwise phase separation). It does not
give separation from the moving zero locus of the hard instance.
Indeed, for n=2k, put a=A^n/65^k. Then a and q^n are unit
complex numbers, and a zero is equivalent to
 Re(a*(34+(4-i)*q^n))=-k/65^k.
The target depends on both rotations and the index.
The new bound is not a proof of nonvanishing for this locus.
Although the coordinate update is exact, the full numerator
and denominator require O(n) bits. Binary powering reduces the
number of multiplications but not this output-size barrier.
The 360-state modular model and real rational circle are distinct.

RationalCircleCore.lean: Lean 4.35.0 on DESKTOP-688UDEC,
LEAN_EXIT=0, 3.63 s. Five printed theorem reports
(relative_numerator, phase_digits, rational_chord, cross_nonzero,
fixed_target_gap) use only propext, Classical.choice, Quot.sound.
No sorryAx. rational_circle.py: 6000 exact chord checks across
1000 indices and six fixed targets; all PASS, 0.05483 s.
At n=1000 numerator and denominator have 2322 bits.
No newly solved reference sequence, no change to stable engine,
existing verified upper bound, or public preprint.
