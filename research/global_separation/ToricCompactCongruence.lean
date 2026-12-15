import ToricCompactTerm

/-! A typed equality-certificate calculus over compact terms.
Sound in every original World, including worlds in which the successor
is an arbitrary unary function. No finite-search completeness claim. -/
namespace DOAMCompactCongruence
open OAI.NumberTheory.EffectiveVojta.HerbrandSearch
open DOAMCompactTerm

inductive EqCert (hs : List (CTm × CTm)) : CTm → CTm → Type where
  | hyp {a b : CTm} (h : (a,b) ∈ hs) : EqCert hs a b
  | refl (a : CTm) : EqCert hs a a
  | symm {a b : CTm} : EqCert hs a b → EqCert hs b a
  | trans {a b c : CTm} : EqCert hs a b → EqCert hs b c → EqCert hs a c
  | runCongr (k n : Nat) {a b : CTm} :
      EqCert hs a b → EqCert hs (.run k n a) (.run k n b)
  | binCongr (k : Nat) {a b c d : CTm} :
      EqCert hs a b → EqCert hs c d → EqCert hs (.bin k a c) (.bin k b d)
  | merge (k m n : Nat) (a : CTm) :
      EqCert hs (.run k m (.run k n a)) (.run k (m+n) a)
  | zero (k : Nat) (a : CTm) : EqCert hs (.run k 0 a) a

theorem sound (w : World) (e : List w.D) {hs : List (CTm × CTm)}
    (h : ∀ a b, (a,b) ∈ hs → eval w e a = eval w e b)
    {a b : CTm} (c : EqCert hs a b) :
    eval w e a = eval w e b := by
  induction c with
  | hyp hm => exact h _ _ hm
  | refl a => rfl
  | symm c ih => exact ih.symm
  | trans c d ihc ihd => exact ihc.trans ihd
  | runCongr k n c ih => exact congrArg (runEval (w.un k) n) ih
  | binCongr k c d ihc ihd =>
    simp only [eval]
    rw [ihc, ihd]
  | merge k m n a =>
    exact (runEval_add (w.un k) m n (eval w e a)).symm
  | zero k a => rfl

-- Any original universal formula can be instantiated by a compact term
-- without ever changing the semantic statement.
theorem instantiate (w : World) (e : List w.D) (f : Fm) (a : CTm)
    (h : (Fm.all f).eval w e) :
    f.eval w (eval w e a :: e) :=
  h (eval w e a)

-- This certificate uses a single merge node for arbitrary run lengths.
-- Neither the certificate nor its proof construction unfolds the runs.
def numeralMerge (k a m n : Nat) :
    EqCert [] (.run k m (numeral a k n)) (numeral a k (m+n)) :=
  .merge k m n (.con a)

theorem numeralMerge_sound (w : World) (k a m n : Nat) :
    eval w [] (.run k m (numeral a k n)) =
      eval w [] (numeral a k (m+n)) :=
  sound w [] (by simp) (numeralMerge k a m n)

#print axioms sound
#print axioms instantiate
#print axioms numeralMerge_sound
end DOAMCompactCongruence
