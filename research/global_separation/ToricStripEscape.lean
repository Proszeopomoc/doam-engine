import ToricBilinearEscape

/-! Unconditional escape of the two-clock orbit from polynomials of
degree <= 1 in x and arbitrary degree in y. No zero hypothesis,
no Vojta inequality, no bound on the number of rows. -/
namespace DOAMStripEscape
open GlobalSeparation DOAMGaussianUpper DOAMToricCut
set_option autoImplicit false
set_option maxHeartbeats 10000000

theorem y_den_bez (n : Nat) : Bez (Y n) (E n) := by
  have h : Bez V (conj V) := ⟨⟨-5,2⟩,⟨4,4⟩,by decide⟩
  have j : Bez ⟨8,-2⟩ (conj V) := ⟨⟨-5,0⟩,⟨11,4⟩,by decide⟩
  exact bez_product _ _ _ (bez_symm _ _ (bez_pow _ _ (bez_symm _ _ j) n))
    (bez_both_powers _ _ h n n)

-- Descending coefficient order in y. Each coefficient is a*x+c.
-- This is the homogeneous polynomial obtained by clearing denominators.
def evalStrip (x u y v : G) : List (G × G) → G
  | [] => zero
  | ac::rs => add (mul (row ac.1 ac.2 x u) (gp y rs.length))
      (mul v (evalStrip x u y v rs))

theorem leading_divisible (a y v tail : G) (m : Nat)
    (hbez : Bez y v)
    (hz : add (mul a (gp y m)) (mul v tail)=zero) :
    ∃ w : G, a=mul v w := by
  obtain ⟨r,s,hs⟩ := bez_pow y v hbez m
  refine ⟨minus (mul a s) (mul r tail),?_⟩
  calc
    a = mul a one := by apply geq <;> simp [one,mul]
    _ = mul a (add (mul r (gp y m)) (mul s v)) := by rw [hs]
    _ = add (mul r (add (mul a (gp y m)) (mul v tail)))
        (mul v (minus (mul a s) (mul r tail))) := by
      apply geq <;> simp [minus,mul,add] <;> grind
    _ = _ := by rw [hz]; apply geq <;> simp [zero,mul,add]

theorem smaller_divisible_zero (a v w : G) (h : a=mul v w)
    (hn : N a<N v) : a=zero := by
  have H := congrArg N h
  rw [N_mul] at H
  have hw : N w=0 := by
    by_cases hw : N w=0
    · exact hw
    · have J := Nat.mul_le_mul_left (N v) (show 1≤N w by omega)
      simp only [Nat.mul_one] at J
      omega
  apply (N_zero a).mp
  rw [H,hw,Nat.mul_zero]

theorem strip_escape (n B : Nat)
    (hB : B<5^n) (hgap : 138*B*5^n<13^n)
    (rs : List (G × G))
    (hcoeff : ∀ ac ∈ rs, N ac.1≤B ∧ N ac.2≤B)
    (hz : evalStrip (X n) (D n) (Y n) (E n) rs=zero) :
    ∀ ac ∈ rs, ac.1=zero ∧ ac.2=zero := by
  induction rs with
  | nil => simp
  | cons ac rs ih =>
    have hac := hcoeff ac (by simp)
    have htail : ∀ bc ∈ rs, N bc.1≤B ∧ N bc.2≤B := by
      intro bc hb
      exact hcoeff bc (by simp [hb])
    have ⟨hx,hu,hv⟩ := orbit_norms n
    change add (mul (row ac.1 ac.2 (X n) (D n)) (gp (Y n) rs.length))
      (mul (E n) (evalStrip (X n) (D n) (Y n) (E n) rs))=zero at hz
    obtain ⟨w,hw⟩ := leading_divisible _ _ _ _ _ (y_den_bez n) hz
    have H := row_norm_bound ac.1 ac.2 n B hac.1 hac.2
    have hr : row ac.1 ac.2 (X n) (D n)=zero := by
      apply smaller_divisible_zero _ _ _ hw
      rw [hv]
      exact Nat.lt_of_le_of_lt H hgap
    have hupos : 0<N (D n) := by rw [hu]; exact Nat.pow_pos (by decide)
    have hsmall : N ac.1<N (D n) := by rw [hu]; exact Nat.lt_of_le_of_lt hac.1 hB
    have hpair := row_escape _ _ _ _ (x_den_bez n) hupos hsmall hr
    rw [hr] at hz
    have J : add (mul zero (gp (Y n) rs.length))
        (mul (E n) (evalStrip (X n) (D n) (Y n) (E n) rs)) =
        mul (E n) (evalStrip (X n) (D n) (Y n) (E n) rs) := by
      apply geq <;> simp [zero,add,mul]
    rw [J] at hz
    have K := congrArg N hz
    rw [N_mul,hv,show N zero=0 by decide] at K
    have hzero := (Nat.mul_eq_zero.mp K).resolve_left
      (Nat.ne_of_gt (Nat.pow_pos (by decide : 0<13)))
    have hrest := ih htail ((N_zero _).mp hzero)
    intro bc hb
    rcases List.mem_cons.mp hb with he|he
    · rw [he]; exact hpair
    · exact hrest bc he

theorem strip_exp_margin (n : Nat) (hn : 32≤n) :
    138*10^n<13^n := by
  obtain ⟨j,hj⟩ : ∃ j : Nat, n=32+j := ⟨n-32,by omega⟩
  subst n
  clear hn
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [show 32+(j+1)=32+j+1 by omega,Nat.pow_succ,Nat.pow_succ]
    have H := Nat.mul_lt_mul_of_pos_right ih (by decide : 0<10)
    have J := Nat.mul_le_mul_left (13^(32+j)) (by decide : 10≤13)
    calc
      _ = (138*10^(32+j))*10 := by grind
      _ < 13^(32+j)*10 := H
      _ ≤ _ := J

theorem unconditional_strip_escape (n : Nat) (hn : 32≤n)
    (rs : List (G × G))
    (hcoeff : ∀ ac ∈ rs, N ac.1≤2^n ∧ N ac.2≤2^n)
    (hz : evalStrip (X n) (D n) (Y n) (E n) rs=zero) :
    ∀ ac ∈ rs, ac.1=zero ∧ ac.2=zero := by
  apply strip_escape n (2^n) _ _ rs hcoeff hz
  · exact Nat.pow_lt_pow_left (by decide) (by omega)
  · have H := strip_exp_margin n hn
    rw [show (10:Nat)=2*5 by decide,Nat.mul_pow] at H
    simpa only [Nat.mul_assoc] using H

end DOAMStripEscape
#print axioms DOAMStripEscape.y_den_bez
#print axioms DOAMStripEscape.leading_divisible
#print axioms DOAMStripEscape.smaller_divisible_zero
#print axioms DOAMStripEscape.strip_escape
#print axioms DOAMStripEscape.strip_exp_margin
#print axioms DOAMStripEscape.unconditional_strip_escape
