import Lean
namespace OrbitalContactRegions
theorem discriminant (x y z w : Int) :
 4*(x*x+y*y)*(z*z+w*w) -
 ((x+z)^2+(y+w)^2-(x*x+y*y)-(z*z+w*w))^2 =
 4*(x*w-y*z)^2 := by grind
theorem regions (L C H : Int) (h : L < H) :
 (0 < (H-C)*(C-L) ↔ L<C ∧ C<H) ∧
 ((H-C)*(C-L)=0 ↔ C=L ∨ C=H) ∧
 ((H-C)*(C-L)<0 ↔ C<L ∨ H<C) := by
 have hp : L<C → C<H → 0 < (H-C)*(C-L) := fun a b => Int.mul_pos (by omega) (by omega)
 have hn : C<L → (H-C)*(C-L)<0 := fun a => Int.mul_neg_of_pos_of_neg (by omega) (by omega)
 have hn2 : H<C → (H-C)*(C-L)<0 := fun a => Int.mul_neg_of_neg_of_pos (by omega) (by omega)
 have hz : (H-C)*(C-L)=0 ↔ C=L ∨ C=H := by
  rw [Int.mul_eq_zero]
  omega
 constructor
 · constructor
   · intro p
     by_cases a : C<L
     · have := hn a
       omega
     by_cases b : H<C
     · have := hn2 b
       omega
     have nz : ¬ (C=L ∨ C=H) := fun e => by have := hz.mpr e; omega
     omega
   · exact fun a => hp a.1 a.2
 · refine ⟨hz, ?_⟩
   constructor
   · intro p
     by_cases e : C < L ∨ H < C
     · exact e
     · have ne : ¬ (C=L ∨ C=H) := fun a => by have := hz.mpr a; omega
       have pp := hp (by omega) (by omega)
       omega
   · intro a
     exact a.elim hn hn2
#print axioms discriminant
#print axioms regions
end OrbitalContactRegions
