import UpperTightCore
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2000
namespace DOAMConcreteDirectABC
open GlobalSeparation

-- The explicit growth function in the external proof, for d >= 2000,
-- where max(max d 10) 2000 = d.
def growth (d m : Nat) : Nat :=
  ((100*m^3)^200 * 3^(100*d^2))^((85*d+94)*530)

def K (d : Nat) : Nat := 760*((85*d+94)*530)

theorem growth_le (d m : Nat) (hd : 38<=d)
    (hm : 2^(d^2)<=m) : growth d m <= m^(K d) := by
  have Hdd : 1400<=d^2 := by
    exact Nat.le_trans (by decide : 1400<=38^2) (Nat.pow_le_pow_left hd 2)
  have H100 : 100^200<=m :=
    Nat.le_trans (by decide : 100^200<=2^1400)
      (Nat.le_trans (Nat.pow_le_pow_right (by decide : 0<2) Hdd) hm)
  have H3 : 3^(100*d^2)<=m^159 := by
    calc
      _ = (3^100)^(d^2) := by rw [Nat.pow_mul]
      _ <= (2^159)^(d^2) := Nat.pow_le_pow_left (by decide) _
      _ = (2^(d^2))^159 := by
        rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 159]
      _ <= _ := Nat.pow_le_pow_left hm _
  have P : (100*m^3)^200*3^(100*d^2)<=m^760 := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
    have H := Nat.mul_le_mul (Nat.mul_le_mul_right (m^600) H100) H3
    calc
      _ <= m*m^600*m^159 := H
      _ = m^1*m^600*m^159 := by simp
      _ = m^760 := by rw [← Nat.pow_add, ← Nat.pow_add]
  unfold growth K
  rw [Nat.pow_mul m 760]
  exact Nat.pow_le_pow_left P _

def d9 : Nat := 2^34+1
def E9 : Nat := 2^28*9^2*(9+300)*d9^2*K d9

theorem depth9 : 4*9-9/11-2=34 := by decide
theorem d9_large : 2000<=d9 := by decide
theorem K9_value : K d9=588204361193893200 := by decide
theorem E9_value : E9=1166410236313396069504678092037548898177756692480000 := by decide
theorem E9_range : 37767<E9 ∧ E9<2^170 ∧ 20*E9<2^174 := by decide

-- Convert the already certified 619/699 gap to 8/9.
theorem gap9 (c R : Nat) (hc : 0<c) (h : R^699<c^619) :
    R^9<c^8 := by
  by_cases H : R^9<c^8
  · exact H
  · have L := Nat.pow_le_pow_left (Nat.le_of_not_gt H) 699
    have U := Nat.pow_lt_pow_left h (by decide : 9≠0)
    rw [← Nat.pow_mul, ← Nat.pow_mul] at L U
    have F : c^5571<=c^5592 := Nat.pow_le_pow_right hc (by decide)
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans F L) U)

-- Integer-power specialization of the external log-radical theorem
-- at j=9. This is a visible hypothesis, NOT a new axiom.
def Threshold9 (rad : Nat → Nat) (B : Nat) : Prop :=
  ∀ a b c : Nat, 0<a → 0<b → a+b=c → a.gcd b=1 →
    4^B<=c → c^8<(rad (a*b*c))^9

theorem hard_nonzero_direct (rad : Nat → Nat) (laws : RadicalLaws rad)
    (B n : Nat) (abc : Threshold9 rad B) (hn : max 2147483648 B<=n) :
    hard n≠0 := by
  intro hz
  have he := zero_even n hz
  let k := n/2
  have hn2 : n=2*k := by dsimp [k]; omega
  have hk : 1073741824<=k := by omega
  have hz2 : hard (2*k)=0 := by rw [← hn2]; exact hz
  obtain ⟨a,b,c,ha,hb,hab,hcop,hheight,hheight2,hR⟩ :=
    DOAMUpperTight.sharper_triple rad laws k (by omega) hz2
  have hgap := DOAMUpperTight.radical_gap_tight k c (rad (a*b*c)) hk hheight2 hR
  have G := gap9 c (rad (a*b*c)) (by omega) hgap
  have H : 4^B<=4^(2*k) := Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.lt_asymm G (abc a b c ha hb hab hcop (Nat.le_trans H hheight))

-- Keep enormous bounds symbolic, avoiding kernel evaluation of 2^E9.
theorem lift_cutoff (rad : Nat → Nat) (laws : RadicalLaws rad)
    (B U n : Nat) (hB : B<=U) (abc : Threshold9 rad B)
    (hn : max 2147483648 U<=n) : hard n≠0 :=
  hard_nonzero_direct rad laws B n abc (by omega)

#print axioms growth_le
#print axioms depth9
#print axioms d9_large
#print axioms K9_value
#print axioms E9_value
#print axioms E9_range
#print axioms gap9
#print axioms hard_nonzero_direct
#print axioms lift_cutoff
end DOAMConcreteDirectABC
