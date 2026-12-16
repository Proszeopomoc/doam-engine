from pathlib import Path
import json,re,sys,math
sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
base=here.parent.parent
def load(path):return json.loads((base/path).read_text(encoding="utf-8-sig"))
f=load("exceptional_primes/oco_cross_frobenius_report.json")
s=load("exceptional_primes/oco_large_cofactor_report.json")
a=load("exceptional_primes/oco_support_projection_report.json")
R=[int(r["rough"]) for r in f["rows"]]
P=[math.prod(p**e for p,e in r["removed"]) for r in f["rows"]]
N=int(f["rough_lcm"])
assert N==math.prod(R)
lean=r'''import OCOCheckpointCore
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000
namespace OCOCheckpointNumbers
open OCOCheckpoint
def gmul (a b : Int × Int) : Int × Int :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def gp (a : Int × Int) : Nat → Int × Int
  | 0 => (1,0)
  | k+1 => gmul (gp a k) a
def readF (neg conj : Bool) : Nat :=
  let A : Int × Int := if neg != conj then (8,-1) else (8,1)
  let B : Int × Int := if neg != conj then (-4,-7) else (-4,7)
  let CA := gmul (34,0) (gp (8,1) 4)
  let CB := gmul (4,1) (gp (-4,7) 4)
  let c : Int := if neg then 4*65^240 else 4
  (c+2*(gmul CA (gp A 240)).1+2*(gmul CB (gp B 240)).1).natAbs

def r1 : Nat := @R1@
def r2 : Nat := @R2@
def r3 : Nat := @R3@
def r4 : Nat := @R4@
def N : Nat := @N@
theorem branch_factors :
    readF false false = @P1@*r1 ∧ readF false true = @P2@*r2 ∧
    readF true false = @P3@*r3 ∧ readF true true = @P4@*r4 := by native_decide
theorem pairwise_coprime :
    Nat.gcd r1 r2=1 ∧ Nat.gcd r1 r3=1 ∧ Nat.gcd r1 r4=1 ∧
    Nat.gcd r2 r3=1 ∧ Nat.gcd r2 r4=1 ∧ Nat.gcd r3 r4=1 := by native_decide
theorem envelope_product : N=r1*r2*r3*r4 := by native_decide
theorem envelope_bits : 2^4305≤N ∧ N<2^4306 := by native_decide
theorem cap8 : 4+48*(5*N^8)<2^37767 := by native_decide
theorem cap25_positive : 4+48*(5*(r1*r2)^25)<2^37767 := by native_decide
theorem cap8_excludes (C : Nat) (hd : C∣N^8)
    (h : 2^37767≤4+48*(5*C)) : False := by
  apply index_exclusion hd
  · exact Nat.pow_pos (by decide : 0<N)
  · exact h
  · exact cap8
theorem min_et (e t : Nat) (he : 1≤e)
    (ht : t=5 ∨ 295≤t) (h5 : t=5 → 61≤e) : 295≤e*t := by
  rcases ht with H|H
  · have H' := h5 H
    rw [H]
    omega
  · exact Nat.le_trans H (by simpa using Nat.mul_le_mul_right t he)
def projectionBound : Nat := @PROJ@
theorem projection_bits : 2^5609≤projectionBound ∧ projectionBound<2^5610 := by native_decide
#print axioms branch_factors
#print axioms pairwise_coprime
#print axioms envelope_product
#print axioms envelope_bits
#print axioms cap8
#print axioms cap25_positive
#print axioms cap8_excludes
#print axioms min_et
#print axioms projection_bits
end OCOCheckpointNumbers
'''
for i,x in enumerate(R,1):lean=lean.replace("@R"+str(i)+"@",str(x))
for i,x in enumerate(P,1):lean=lean.replace("@P"+str(i)+"@",str(x))
lean=lean.replace("@N@",str(N)).replace("@PROJ@",a["best"]["bound"])
(here/"OCOCheckpointNumbers.lean").write_text(lean,encoding="utf8",newline="\n")
