import Lean

namespace DOAMGeometry

structure G where
  re : Int
  im : Int

def dot (a b : G) : Int := a.re*b.re+a.im*b.im
def cross (a b : G) : Int := a.re*b.im-a.im*b.re
def norm (a : G) : Int := a.re*a.re+a.im*a.im

theorem lagrange (a b : G) :
    dot a b * dot a b + cross a b * cross a b = norm a * norm b := by
  simp [dot,cross,norm]
  grind

theorem necessary_square (a b : G) (k : Int)
    (h : 2*dot a b + 2*k = 0) :
    ∃ c : Int, c*c = norm a * norm b - k*k := by
  have hd : dot a b = -k := by omega
  have H := lagrange a b
  rw [hd] at H
  exact ⟨cross a b,by grind⟩

theorem square_obstruction (a b : G) (k : Int)
    (h : ¬ ∃ c : Int, c*c = norm a * norm b - k*k) :
    2*dot a b + 2*k ≠ 0 := by
  intro hz
  exact h (necessary_square a b k hz)

end DOAMGeometry
#print axioms DOAMGeometry.lagrange
#print axioms DOAMGeometry.necessary_square
#print axioms DOAMGeometry.square_obstruction
