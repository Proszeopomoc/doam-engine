import Lean
namespace OCOInverseLift
theorem expansion (a b : Int) (n : Nat) :
    ∃ q : Int, (a+b)^(n+1) = a^(n+1) + (n+1:Int)*b*a^n + b^2*q := by
  induction n with
  | zero => exact ⟨0, by simp [Int.pow_succ]⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨(n+1:Int)*a^n+q*(a+b), ?_⟩
    rw [Int.pow_succ (a+b),hq,Int.pow_succ a (n+1),Int.pow_succ a n]
    simp only [Int.natCast_succ]
    grind

theorem same_residue_unique (p a b t : Int) (n : Nat)
    (hp : p=(n+1:Int)) (hab : b=a+p*t)
    (ha : ∃ q : Int, a^(n+1)-a=p^2*q)
    (hb : ∃ q : Int, b^(n+1)-b=p^2*q) :
    ∃ q : Int, b-a=p^2*q := by
  obtain ⟨q,hq⟩ := expansion a (p*t) n
  obtain ⟨u,hu⟩ := ha
  obtain ⟨v,hv⟩ := hb
  refine ⟨t*a^n+t^2*q+u-v, ?_⟩
  rw [← hab] at hq
  rw [← hp] at hq
  grind

theorem nonzero_delta_counterexample :
    (1:Int)^7-1=0 ∧ (30:Int)^7-30=49*446326530 ∧ (30:Int)-1=29 := by decide
#print axioms expansion
#print axioms same_residue_unique
#print axioms nonzero_delta_counterexample
end OCOInverseLift
