import UpperTightCore
import ConcreteAlpogeUpper
set_option maxHeartbeats 1000000
namespace DOAMConcreteAlpoge
open GlobalSeparation

-- The integer-power specialization of the external rational ABC statement.
-- This is an explicit hypothesis, not a local axiom or imported proof.
def ABC8 (rad : Nat → Nat) (T : Nat) : Prop :=
  ∀ a b c : Nat, 0<a → 0<b → a+b=c → a.gcd b=1 →
    c^8≤(2^T)^8*(rad (a*b*c))^9

theorem hard_bound (rad : Nat → Nat) (laws : RadicalLaws rad)
    (T n : Nat) (abc : ABC8 rad T) (hn : 2147483648≤n)
    (hz : hard n=0) : 7*n<932*T := by
  have he := zero_even n hz
  let k := n/2
  have hn2 : n=2*k := by dsimp [k]; omega
  have hk : 1073741824≤k := by omega
  have hz2 : hard (2*k)=0 := by rw [← hn2]; exact hz
  obtain ⟨a,b,c,ha,hb,hab,hcop,hheight,hheight2,hR⟩ :=
    DOAMUpperTight.sharper_triple rad laws k (by omega) hz2
  have gap := DOAMUpperTight.radical_gap_tight k c (rad (a*b*c)) hk hheight2 hR
  have H := concrete_bound (2*k) c (rad (a*b*c)) T hheight gap
    (abc a b c ha hb hab hcop)
  omega

theorem hard_nonzero_above (rad : Nat → Nat) (laws : RadicalLaws rad)
    (T n : Nat) (abc : ABC8 rad T)
    (hn : max 2147483648 (134*T)≤n) : hard n≠0 := by
  intro hz
  have h := hard_bound rad laws T n abc (by omega) hz
  omega

#print axioms hard_bound
#print axioms hard_nonzero_above
end DOAMConcreteAlpoge
