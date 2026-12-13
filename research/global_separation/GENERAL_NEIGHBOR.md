# General neighbor separation and orbital chord (2026-12-13)

## Exact determinant for variable shifts
Let n=2k and compare n+2h. AxisAt is the previously verified pair
of Hensel projection equations. Write lambda=(4+7I)^2,
C=I(I-4), with I=2 mod5 on the coherent 5-adic branch.
Then modulo 5^(2k):
  r_k = -I*k+C*lambda^k
  r_(k+h) = -I*(k+h)+C*lambda^(k+h)
  D=k*r_(k+h)-(k+h)*r_k
    = C*lambda^k*(k*(lambda^h-1)-h).
At 13, coherence gives 13^(2k) | D.

For h=2*5^e*s with 5^(e+1) not dividing h, and e+1<=2k,
lambda^2=1 mod5 and fifth-power lifting implies
lambda^h=1 mod5^(e+1). Both C and lambda are units mod5.
Consequently D is nonzero modulo 5^(e+1), so
|D|>=13^(2k).
This proves arbitrary even-shift separation (subject to the
explicit low-digit precision condition). It neither assumes
constant velocity nor assumes that the two orbital points share
a ray. If both residues satisfy their outer bounds, then
|D| <= 39*((k+h)*65^k+k*65^(k+h)).
The strict reverse inequality gives the no-two-window theorem.

## Full existing CRT progression
The recorded factor_structure.json gives n=r+j*L, j>=0.
The exact full step L has 5479 digits, while h=L/2 has
5478 digits (correcting the earlier approximate step-size label).
k0=r/2, k=k0+j*h.
The finite checks in general_neighbor.py confirm:
- v5(h)=3; h=250 mod625; lambda=159 mod625;
  lambda^h=1 mod625 and bracket=375 mod625.
- k0/h approximately 0.47718329135727616.
- h=25*t, t>=32, and e+1<=2*k0.
- k0+4*h>=110*t>k0+3*h.
The Lean growth theorem huge_growth proves that h=25*t,
t>=32 and k>=110*t suffice for the strict inequality.
Its induction uses 169^110>2*65^135 and 12870*t<2^t.
It never evaluates the enormous powers for actual k.
Therefore the generic no-two-window theorem applies to each
pair starting at j>=4 (fifth candidate onward), conditional
only on the recorded CRT candidate restriction, which is an
existing exact Python certificate, not a fully Lean-reflected
CRT lower-bound theorem. No computation of an axis residue
at such a candidate has been performed. No conclusion that
all isolated hits are absent.

## True 2D orbital comparison
Write W_k=P_k+Q_k with
P_k=34(8+i)^(2k), Q_k=(4-i)(4+7i)^(2k).
Define A_h=(8+i)^(2h), B_h=(4+7i)^(2h).
Exactly:
 W_(k+h)-A_h W_k=(B_h-A_h)Q_k
 |W_(k+h)-A_h W_k|^2
   =17*65^(2k)*|B_h-A_h|^2.
The first point is rotated AND expanded by the main orbit,
rather than translated on a line. After dividing by 65^(k+h)
the residual distance is 2*sqrt(17)*abs(sin(h*(beta-alpha))),
alpha=arg(8+i), beta=arg(4+7i).
This real-valued expression follows from the complex chord
identity; the Lean module checks the exact Gaussian integer
identity and its squared norm, not the trigonometric expression.
The distance depends on h and need not be monotone. The chord
identity does not imply a second zero from a hypothetical first.
56 exact Python chord tests passed.

## Verification and scope
GeneralNeighborCore.lean: Lean 4.35.0 on DESKTOP-688UDEC,
LEAN_EXIT=0 (4.12 s), all nine printed axiom reports contain
only propext, Classical.choice, Quot.sound. No sorryAx.
The new generic determinant, growth, no-two-window, and
rotating chord theorems are fully checked. Finite hypotheses
of the huge step are checked by Python. The preceding
NeighborAxisCore CI run 49147113946 was successful.
New CI includes GeneralNeighborCore. No changes to stable
engine, public preprint, or existing verified EffectiveABC
upper bound. No additional globally resolved sequences.
