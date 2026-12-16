import Lean
namespace OCOReflectionNorm
theorem eliminate_second (a b c d x y s t M N : Int)
    (hm : M=a*x+c*s) (hn : N=b*y+d*t)
    (h1 : x*x+y*y=1) (h2 : s*s+t*t=1) :
    (d*d*a*a-c*c*b*b)*x*x-2*d*d*M*a*x-
      2*c*c*N*b*y+d*d*M*M+c*c*N*N+c*c*b*b-c*c*d*d=0 := by
  subst M
  subst N
  grind

theorem quartic (A B C F x y : Int)
    (h : A*x*x+B*x+C*y+F=0) (hn : x*x+y*y=1) :
    (A*x*x+B*x+F)*(A*x*x+B*x+F)=C*C*(1-x*x) := by
  have he : A*x*x+B*x+F= -(C*y) := by omega
  rw [he]
  grind

#print axioms eliminate_second
#print axioms quartic
end OCOReflectionNorm
