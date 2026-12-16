import Lean
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 300
namespace DOAMJoint65

-- Exact low-order residues from the two selected split embeddings.
theorem split_roots :
    (7^2+1)%25=0 ∧ 7%5=2 ∧
    (239^2+1)%2197=0 ∧ 239%13=5 := by decide

theorem residues5 :
    (34*17^4+11*14^4)%25=15 ∧ (4^4*3)%5=3 ∧
    13^20%25=1 ∧ 13^4%25=11 := by decide

theorem residues13 :
    37^136%169=107 ∧ 101^136%169=16 ∧ 72^136%169=48 ∧
    107^136%169=81 ∧ 21^136%169=27 ∧
    107^48%169=53 ∧ 21^48%169=40 ∧
    5^136%169=92 ∧ (48*81)%169=1 := by decide

theorem periods13 :
    37^156%169=1 ∧ 101^156%169=1 ∧ 72^156%169=1 ∧
    107^156%169=1 ∧ 21^156%169=1 ∧ 5^156%169=1 := by decide

theorem periods5 : 17^20%25=1 ∧ 14^20%25=1 ∧ 4^20%5=1 := by decide

theorem correction13 :
    (107*(34*16+103*48))%169=110 ∧
    (1+(34*81*52+74*27*39)*81)%169=66 ∧
    (66*105)%169=1 ∧ (110*105)%169=58 := by decide

-- Reduction of a fixed residue class in the exponent.
theorem periodic (m a t r k : Nat) (hm : 1<m)
    (h : a^t%m=1) : a^(r+t*k)%m=a^r%m := by
  rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod]
  have H := Nat.pow_mod a k m
  have E : (a^t)^k%m=1 := by
    rw [Nat.pow_mod (a^t) k m,h,Nat.one_pow,Nat.mod_eq_of_lt hm]
  rw [E,Nat.mul_one,Nat.mod_mod]

-- This is the normalized joint contact equation, not an assertion
-- of existence of a zero or an identification of the two fields.
private theorem inv5 (q : Nat) (h : (11*q)%25=15) : q%25=15 := by
  have E : (16*(11*q))%25=15 := by rw [Nat.mul_mod 16 (11*q) 25,h]
  have F : 16*(11*q)=q+25*(7*q) := by omega
  rw [F,Nat.add_mul_mod_self_left] at E
  exact E

private theorem inv13 (q : Nat) (h : (92*q)%169=58) : q%169=19 := by
  have E : (79*(92*q))%169=19 := by rw [Nat.mul_mod 79 (92*q) 169,h]
  have F : 79*(92*q)=q+169*(43*q) := by omega
  rw [F,Nat.add_mul_mod_self_left] at E
  exact E

private theorem crt_linear (q a b : Nat) (h : q<4225)
    (ha : 15+25*a=q) (hb : 19+169*b=q) : q=1540 := by
  have E : b+16+25*(27*b)=25*(4*a) := by omega
  have F := congrArg (fun x : Nat => x%25) E
  change (b+16+25*(27*b))%25=(25*(4*a))%25 at F
  rw [Nat.add_mul_mod_self_left] at F
  have Z : (25*(4*a))%25=0 := by rw [Nat.mul_mod]; simp
  rw [Z] at F
  have H := Nat.mod_add_div (b+16) 25
  rw [F] at H
  have b9 : b=9 := by omega
  omega

theorem normalized_crt (q : Nat) (hq : q<4225)
    (h5 : (11*q)%25=15) (h13 : (92*q)%169=58) : q=1540 := by
  have H1 := Nat.mod_add_div q 25
  have H2 := Nat.mod_add_div q 169
  rw [inv5 q h5] at H1
  rw [inv13 q h13] at H2
  exact crt_linear q (q/25) (q/169) hq H1 H2

theorem joint_digits (q : Nat) (hq : q<4225)
    (h5 : (11*q)%25=15) (h13 : (92*q)%169=58) :
    q%65=45 ∧ q/65=23 := by
  rw [normalized_crt q hq h5 h13]
  decide

#print axioms split_roots
#print axioms residues5
#print axioms residues13
#print axioms periods13
#print axioms periods5
#print axioms correction13
#print axioms periodic
#print axioms normalized_crt
#print axioms joint_digits
end DOAMJoint65
