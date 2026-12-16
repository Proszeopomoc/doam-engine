import Lean
namespace OCOQuarticRegular
def Q (A B F x : Int) := A*x*x+B*x+F
def P (A B C F x : Int) := Q A B F x * Q A B F x-C*C*(1-x*x)
def derivative (A B C F x : Int) := 2*Q A B F x*(2*A*x+B)+2*C*C*x
theorem square_lift (q l a p : Int) :
    (q+p*l+p*p*a)^2=q^2+p*(2*q*l)+p*p*(2*q*a+(l+p*a)^2) := by
  grind
theorem quadratic_lift (A B F x p h : Int) :
    Q A B F (x+p*h)=Q A B F x+p*(h*(2*A*x+B))+p*p*(A*h*h) := by
  unfold Q
  grind
theorem derivative_jacobian (a b c d x y s t M N A B C F : Int)
    (hm : M=a*x+c*s) (hn : N=b*y+d*t)
    (ha : A=d*d*a*a-c*c*b*b)
    (hb : B= -2*d*d*M*a) (hc : C= -2*c*c*N*b)
    (hq : Q A B F x= -(C*y)) :
    derivative A B C F x = -4*C*c*d*(b*c*x*t-a*d*y*s) := by
  unfold derivative
  rw [hq]
  have h : 2*A*x+B = -2*c*c*b*b*x-2*d*d*a*c*s := by
    rw [ha,hb,hm]
    grind
  rw [h]
  have hc' : C= -2*c*c*(b*y+d*t)*b := by rw [hc,hn]
  calc
    2 * -(C*y) * (-2*c*c*b*b*x-2*d*d*a*c*s)+2*C*C*x =
      C*(2*(-y)*(-2*c*c*b*b*x-2*d*d*a*c*s)+2*C*x) := by grind
    _ = _ := by
      have hh : 2*(-y)*(-2*c*c*b*b*x-2*d*d*a*c*s)+2*C*x = -4*c*d*(b*c*x*t-a*d*y*s) := by
        rw [hc']
        clear hm hn ha hb hc hq h hc'
        grind
      rw [hh]
      grind

#print axioms square_lift
#print axioms quadratic_lift
#print axioms derivative_jacobian
end OCOQuarticRegular
