import Mathlib
namespace OCOThreeRoutes
 theorem support_disjoint (j : Nat) : Nat.Coprime j (1+12*j) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h := Nat.gcd_dvd_right j (1+12*j)
  have h2 := dvd_mul_of_dvd_right (Nat.gcd_dvd_left j (1+12*j)) 12
  have h3 := Nat.dvd_sub h h2
  simpa using h3
 theorem joint_contact (n a b : Nat) (h5 : 5^(n+1) ∣ a) (h13 : 13^n ∣ b) : 5^(n+1)*13^n ∣ a*b := by
  exact Nat.mul_dvd_mul h5 h13
 theorem norm_separator (n N : Nat) (hN : 0 < N) (hd : 13^n ∣ N) (hu : N < 13^n) : False := by
  exact (not_lt_of_ge (Nat.le_of_dvd hN hd)) hu
#print axioms support_disjoint
#print axioms joint_contact
#print axioms norm_separator
end OCOThreeRoutes
