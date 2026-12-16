import Lean
namespace OCOCommonPhase
theorem reconstruct (S u v a b c X Y k : Int)
    (hb : a*u+b*v+c*S=1) (hk : v*X-u*Y=S*k) :
    u*(a*X+b*Y)-X=S*(-b*k-c*X) ∧
    v*(a*X+b*Y)-Y=S*(a*k-c*Y) := by
  constructor
  · calc
      u*(a*X+b*Y)-X = (a*u+b*v+c*S-1)*X-b*(v*X-u*Y)-c*S*X := by grind
      _ = _ := by rw [hb,hk]; grind
  · calc
      v*(a*X+b*Y)-Y = (a*u+b*v+c*S-1)*Y+a*(v*X-u*Y)-c*S*Y := by grind
      _ = _ := by rw [hb,hk]; grind

theorem unique_phase (S u v a b c r q k l : Int)
    (hb : a*u+b*v+c*S=1)
    (h1 : u*(r-q)=S*k) (h2 : v*(r-q)=S*l) :
    r-q=S*(a*k+b*l+c*(r-q)) := by
  calc
    r-q = (a*u+b*v+c*S)*(r-q) := by rw [hb]; omega
    _ = a*(u*(r-q))+b*(v*(r-q))+c*S*(r-q) := by grind
    _ = _ := by rw [h1,h2]; grind
#print axioms reconstruct
#print axioms unique_phase
end OCOCommonPhase
