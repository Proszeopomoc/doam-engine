import Lean
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace DOAMConcreteAlpoge

-- The old radical gap and the newly published rational ABC at epsilon=1/8.
-- No external statement is added as an axiom.
theorem cancel_abc (c R K : Nat) (hc : 0<c)
    (gap : R^699<c^619) (abc : c^8≤K^8*R^9) :
    c^21<K^5592 := by
  have H := Nat.pow_le_pow_left abc 699
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at H
  have G := Nat.pow_lt_pow_left gap (by decide : 9≠0)
  rw [← Nat.pow_mul, ← Nat.pow_mul] at G
  have HK : 0<K := by
    by_cases h : K=0
    · subst K
      simp at abc
      have P := Nat.pow_pos (n:=8) hc
      omega
    · omega
  have J := Nat.mul_lt_mul_of_pos_left G (Nat.pow_pos (n:=5592) HK)
  have T : c^5592<K^5592*c^5571 := Nat.lt_of_le_of_lt H J
  have E : c^5592=c^21*c^5571 := by rw [← Nat.pow_add]
  rw [E] at T
  exact Nat.lt_of_mul_lt_mul_right T

theorem concrete_bound (n c R T : Nat) (hc : 4^n≤c)
    (gap : R^699<c^619) (abc : c^8≤(2^T)^8*R^9) :
    7*n<932*T := by
  have C : 0<c := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<4)) hc
  have H := cancel_abc c R (2^T) C gap abc
  have L := Nat.pow_le_pow_left hc 21
  have E : (4^n)^21=2^(42*n) := by
    rw [← Nat.pow_mul]
    change (2^2)^(n*21)=_
    rw [← Nat.pow_mul]
    congr 1
    omega
  rw [E] at L
  rw [← Nat.pow_mul] at H
  have F : 2^(42*n)<2^(T*5592) := Nat.lt_of_le_of_lt L H
  by_cases hn : 7*n<932*T
  · exact hn
  · have X : T*5592≤42*n := by omega
    exact False.elim ((Nat.not_lt_of_ge
      (Nat.pow_le_pow_right (by decide : 0<2) X)) F)

theorem bound_134 (n c R T : Nat) (hc : 4^n≤c)
    (gap : R^699<c^619) (abc : c^8≤(2^T)^8*R^9) :
    n<134*T := by
  have H := concrete_bound n c R T hc gap abc
  omega

theorem tower_input : 12*7+90=174 := by decide
theorem gap_input : 8*699-9*619=21 := by decide

-- Only this modest symbolic lower comparison is evaluated.
theorem lower_gap (t : Nat) (ht : 37767<t) : (2:Nat)^37767 < 134*2^t := by
  have J := Nat.pow_lt_pow_right (by decide : 1<(2:Nat)) ht
  have L : (2:Nat)^t≤134*2^t := by omega
  exact Nat.lt_of_lt_of_le J L

theorem concrete_log_gap : 37767 < (2:Nat)^174 := by decide

#print axioms cancel_abc
#print axioms concrete_bound
#print axioms bound_134
#print axioms tower_input
#print axioms gap_input
#print axioms lower_gap
#print axioms concrete_log_gap
end DOAMConcreteAlpoge
