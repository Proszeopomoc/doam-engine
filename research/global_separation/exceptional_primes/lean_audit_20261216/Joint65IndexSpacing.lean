import Lean
namespace Joint65IndexSpacing
theorem spacing (n m G B a b : Int)
    (hB : B > 0) (hn : G=n+1540*B+4225*B*a)
    (hm : G=m+4225*B*b) (hlt : n<m) :
    m-n ≥ 1540*B := by
  have h : m-n=B*(1540+4225*(a-b)) := by grind
  have hk : 0 < 1540+4225*(a-b) := by
    apply Classical.byContradiction
    intro hh
    have hh' : 1540+4225*(a-b) ≤ 0 := by omega
    have hz := Int.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ B by omega) hh'
    omega
  have hk' : 0 ≤ a-b := by omega
  have hz := Int.mul_nonneg (show 0 ≤ B by omega) (show 0 ≤ 4225*(a-b) by omega)
  grind
#print axioms spacing
end Joint65IndexSpacing
