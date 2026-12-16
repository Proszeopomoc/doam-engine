import OCOCheckpointCore
namespace OCOCheckpoint

theorem odd_flip (b y : Nat) (hy : y%2=1) :
    R (2*b) (y*(1+b)) (y+b) := by
  have E : y=2*(y/2)+1 := by omega
  have H : y*b=b+(2*b)*(y/2) := by
    calc
      y*b = (2*(y/2)+1)*b := congrArg (fun x => x*b) E
      _ = _ := by
        simp only [Nat.add_mul,Nat.one_mul]
        have T : 2*(y/2)*b=(2*b)*(y/2) := by ac_rfl
        rw [T,Nat.add_comm]
  unfold R
  rw [Nat.mul_add,Nat.mul_one,H,← Nat.add_assoc,Nat.add_mul_mod_self_left]

theorem exponent_budget (p e v : Nat) (hp : p<2^1363)
    (he : e<4*p^2) (hv : v≤1363) : e<2^(4092-v) := by
  have H : p^2≤(2^1363)^2 := Nat.pow_le_pow_left (Nat.le_of_lt hp) 2
  have H' := Nat.mul_le_mul_left 4 H
  have E : 4*(2^1363)^2=2^2728 := by
    calc
      4*(2^1363)^2 = 2^2*2^(1363*2) := by rw [Nat.pow_mul]
      _ = 2^2728 := by rw [← Nat.pow_add]
  rw [E] at H'
  have T : 2728≤4092-v := by omega
  have U : 2^2728≤2^(4092-v) := Nat.pow_le_pow_right (by decide : 0<2) T
  exact Nat.lt_of_lt_of_le he (Nat.le_trans H' U)

theorem exponent_budget_unique (p e f v : Nat)
    (hp : p<2^1363) (he : e<4*p^2) (hf : f<4*p^2)
    (hv : v≤1363) (h : R (2^(4092-v)) e f) : e=f :=
  r_small (exponent_budget p e v hp he hv) (exponent_budget p f v hp hf hv) h

#print axioms odd_flip
#print axioms exponent_budget
#print axioms exponent_budget_unique
end OCOCheckpoint
