import OAI.NumberTheory.EffectiveVojta.HerbrandSearch.Language

/-! Compact term layer. A run stores an arbitrary count, not a chain of
successor applications. The semantics remains that of every original World.
This is not a replacement for the Herbrand checker. -/
namespace DOAMCompactTerm
open OAI.NumberTheory.EffectiveVojta.HerbrandSearch

inductive CTm where
  | var (i : Nat)
  | con (k : Nat)
  | run (k count : Nat) (base : CTm)
  | bin (k : Nat) (left right : CTm)

def runEval (f : A -> A) : Nat -> A -> A
  | 0, x => x
  | n+1, x => f (runEval f n x)

def runExpand (k : Nat) : Nat -> Tm -> Tm
  | 0, t => t
  | n+1, t => .un k (runExpand k n t)

def eval (w : World) (e : List w.D) : CTm -> w.D
  | .var i => e[i]?.getD (w.con 0)
  | .con k => w.con k
  | .run k n t => runEval (w.un k) n (eval w e t)
  | .bin k l r => w.bin k (eval w e l) (eval w e r)

def expand : CTm -> Tm
  | .var i => .var i
  | .con k => .con k
  | .run k n t => runExpand k n (expand t)
  | .bin k l r => .bin k (expand l) (expand r)

theorem runEval_add (f : A -> A) (m n : Nat) (x : A) :
    runEval f (m+n) x = runEval f m (runEval f n x) := by
  induction m with
  | zero => simp [runEval]
  | succ m ih => rw [Nat.succ_add]; simp only [runEval, ih]

theorem runExpand_eval (w : World) (e : List w.D) (k n : Nat) (t : Tm) :
    (runExpand k n t).eval w e = runEval (w.un k) n (t.eval w e) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [runExpand, Tm.eval, runEval, ih]

theorem expand_eval (w : World) (e : List w.D) (t : CTm) :
    (expand t).eval w e = eval w e t := by
  induction t with
  | var i => rfl
  | con k => rfl
  | run k n t ih => simp only [expand, eval, runExpand_eval, ih]
  | bin k l r il ir => simp only [expand, Tm.eval, eval, il, ir]

-- Smart constructor: merge adjacent applications of the same symbol.
def push (k : Nat) : CTm -> CTm
  | .run j n t => if k = j then .run j (n+1) t else .run k 1 (.run j n t)
  | t => .run k 1 t

theorem push_eval (w : World) (e : List w.D) (k : Nat) (t : CTm) :
    eval w e (push k t) = w.un k (eval w e t) := by
  cases t with
  | var i => rfl
  | con j => rfl
  | bin j l r => rfl
  | run j n t =>
    simp only [push]
    split
    next h => subst k; rfl
    next h => rfl

def compress : Tm -> CTm
  | .var i => .var i
  | .con k => .con k
  | .un k t => push k (compress t)
  | .bin k l r => .bin k (compress l) (compress r)

theorem compress_eval (w : World) (e : List w.D) (t : Tm) :
    eval w e (compress t) = t.eval w e := by
  induction t with
  | var i => rfl
  | con k => rfl
  | un k t ih => simp only [compress, push_eval, Tm.eval, ih]
  | bin k l r il ir => simp only [compress, eval, Tm.eval, il, ir]

def numeral (zeroTag succTag n : Nat) : CTm := .run succTag n (.con zeroTag)

theorem numeral_eval (w : World) (zeroTag succTag n : Nat) :
    eval w [] (numeral zeroTag succTag n) =
      (Clock.mk (.con zeroTag) (.un succTag (.var 0))).num w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change w.un succTag (eval w [] (numeral zeroTag succTag n)) =
      (Clock.mk (.con zeroTag) (.un succTag (.var 0))).num w (n+1)
    rw [ih]
    rfl

def nodeCount : CTm -> Nat
  | .var _ | .con _ => 1
  | .run _ _ t => 1 + nodeCount t
  | .bin _ l r => 1 + nodeCount l + nodeCount r

theorem numeral_nodes (a b n : Nat) : nodeCount (numeral a b n) = 2 := rfl

#print axioms runEval_add
#print axioms runExpand_eval
#print axioms expand_eval
#print axioms push_eval
#print axioms compress_eval
#print axioms numeral_eval
#print axioms numeral_nodes
end DOAMCompactTerm
