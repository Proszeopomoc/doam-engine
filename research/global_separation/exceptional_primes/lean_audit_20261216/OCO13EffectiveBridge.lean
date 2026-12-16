import OCO13PadicRoot
import Mathlib.Algebra.Polynomial.AlgebraMap
namespace DOAMHard13ContactGap
local instance : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem actual_zero_contact_norm (j : Nat) (hz : zeroAt j) :
    ‖(n j : PadicInt 13)-gamma13‖ ≤ (13:ℝ)^(-(n j:Int)) := by
  change ‖(n j : PadicInt 13)-gamma13‖ ≤ ((13:Nat):ℝ)^(-(n j:Int))
  rw [PadicInt.norm_le_pow_iff_mem_span_pow (p:=13), ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, actual_zero_contact_residue j (n j) (by omega) hz, sub_self]

-- A finite polynomial certificate transfers contact to an ordinary integer.
theorem polynomial_contact (j : Nat) (hz : zeroAt j) (P : Polynomial Int)
    (hp : Polynomial.eval₂ (Int.castRingHom (PadicInt 13)) gamma13 P = 0) :
    (13:Int)^(n j) ∣ P.eval (n j:Int) := by
  let f := PadicInt.toZModPow (p:=13) (n j)
  have H := congrArg f hp
  rw [Polynomial.ringHom_eval₂_intCastRingHom] at H
  have E : f gamma13 = (n j:ZMod (13^n j)) := actual_zero_contact_residue j (n j) (by omega) hz
  rw [E, map_zero] at H
  have H' : ((P.eval (n j:Int):Int):ZMod (13^n j))=0 := by
    change (Int.castRingHom (ZMod (13^n j))) (P.eval (n j:Int))=0
    rw [← Polynomial.eval₂_hom (Int.castRingHom (ZMod (13^n j)))]
    simpa using H
  exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (P.eval (n j:Int)) (13^n j)).mp H'

#print axioms actual_zero_contact_norm
#print axioms polynomial_contact
end DOAMHard13ContactGap
