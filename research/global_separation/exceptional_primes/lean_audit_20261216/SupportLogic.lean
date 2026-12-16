namespace DOAMSupportLogic
set_option maxHeartbeats 2000000

theorem index_coprime (j : Nat) : Nat.Coprime j (1+12*j) := by
  unfold Nat.Coprime
  apply Nat.dvd_one.mp
  have h := Nat.gcd_dvd_right j (1+12*j)
  have h2 := Nat.gcd_dvd_left j (1+12*j)
  have h3 := Nat.dvd_trans h2 (Nat.dvd_mul_left j 12)
  have h4 := Nat.dvd_sub h h3
  rw [show 1+12*j-12*j=1 by omega] at h4
  exact h4

theorem phase37_full (j : Nat)
    (h : j%430132067=426833605 ∨ j%430132067=283743085 ∨ j%430132067=342335363)
    (h2 : j%519563287=389027440) : False := by
  have ha := Nat.mod_mod_of_dvd j (show 37 ∣ 430132067 by decide)
  have hb := Nat.mod_mod_of_dvd j (show 37 ∣ 519563287 by decide)
  rw [h2] at hb
  have h5 : (389027440:Nat)%37=5 := by decide
  rw [h5] at hb
  rcases h with h|h|h
  · rw [h] at ha
    have H : (426833605:Nat)%37=14 := by decide
    rw [H] at ha
    omega
  · rw [h] at ha
    have H : (283743085:Nat)%37=1 := by decide
    rw [H] at ha
    omega
  · rw [h] at ha
    have H : (342335363:Nat)%37=4 := by decide
    rw [H] at ha
    omega

theorem distinct_factors (j p : Nat) (hp : 1<p) (h1 : p ∣ j) (h2 : p ∣ 1+12*j) : False := by
  have h3 := Nat.dvd_trans h1 (Nat.dvd_mul_left j 12)
  have h4 := Nat.dvd_sub h2 h3
  rw [show 1+12*j-12*j=1 by omega] at h4
  have H := Nat.dvd_one.mp h4
  omega

#print axioms index_coprime
#print axioms phase37_full
#print axioms distinct_factors
end DOAMSupportLogic
