import Std
namespace PhaseAudit
abbrev G := Nat × Nat
def mul (p : Nat) (a b : G) : G :=
 ((a.1*b.1+p*p-a.2*b.2)%p,(a.1*b.2+a.2*b.1)%p)
def pw (p : Nat) (a : G) (n : Nat) : G :=
 if n = 0 then (1,0) else
 let z := pw p (mul p a a) (n/2)
 if n%2 = 0 then z else mul p a z
termination_by n
decreasing_by omega
def A : G := (8,1)
def B (p : Nat) : G := (p-4,7)
def negC (p : Nat) (a b : G) : Nat :=
 (100*p+2*b.2-68*a.1-8*b.1)%p
def force (p x : Nat) := negC p (pw p (A.1%p,1) x) (pw p (p-4,7%p) x)
def period (p t : Nat) : Bool :=
 pw p (8%p,1) t == (1,0) && pw p (p-4,7%p) t == (1,0)
theorem seeds :
 (period 7 48 && period 9 24 && period 27 72 && period 53 52 && period 107 11448 &&
 mul 13 A (pw 13 A 12) == A && mul 13 (B 13) (pw 13 (B 13) 12) == B 13 &&
 force 7 4 == 2 && force 9 4 == 1 && force 27 28 == 10 &&
 force 13 4 == 6 && force 53 32 == 52 && force 107 5140 == 73) = true := by native_decide
theorem chain (n : Nat) (h : n%240=4) (a : n%9=1) (b : n%13=6)
 (c : n%27=10) (e : n%53=52) :
 n%72=28 ∧ n%52=32 ∧ n%11448=5140 := by
 constructor
 · clear b c e
   omega
 constructor
 · clear a c e
   omega
 · clear a b
   have h8 : n%8=4 := by clear c e; omega
   clear h
   omega
def scan (p d : Nat) (s t : G) (k : Nat) (a b : G) : Nat → Bool
 | 0 => true
 | r+1 =>
 if negC p a b == 4 && Nat.gcd k d == 1 then
   if (p == 1000357 && (4+240*k)%7 != 2) ||
      (p == 1002377 && (4+240*k)%107 != 73) then
     scan p d s t (k+1) (mul p a s) (mul p b t) r
   else false
 else scan p d s t (k+1) (mul p a s) (mul p b t) r
def check (p : Nat) : Bool :=
 let d := (p-1)/Nat.gcd (p-1) 240
 period p (p-1) && (p != 1000357 || (p-1)%7 == 0) &&
 (p != 1002377 || (p-1)%107 == 0) &&
 scan p d (pw p A 240) (pw p (B p) 240) 0 (pw p A 4) (pw p (B p) 4) d
def primes := ((List.range 643).map fun i => 1000001+4*i).filter fun p =>
 (List.range 1000).all fun j => p%(j+2) != 0
theorem verified : primes.length = 100 ∧ primes.all check = true := by native_decide
#print axioms seeds
#print axioms verified
end PhaseAudit
namespace PhaseAudit
def step (p : Nat) (s a : G) : Nat → G
 | 0 => a
 | i+1 => step p s (mul p a s) i

theorem sound (p d : Nat) (s t : G) (i k r : Nat) (a b : G)
 (ok : scan p d s t k a b r = true) (hi : i < r)
 (unit : Nat.gcd (k+i) d = 1)
 (seven : p = 1000357 → (4+240*(k+i))%7 = 2)
 (large : p = 1002377 → (4+240*(k+i))%107 = 73) :
 negC p (step p s a i) (step p t b i) ≠ 4 := by
 induction i generalizing k r a b with
 | zero =>
   cases r with
   | zero => omega
   | succ r =>
     intro hit
     simp only [step] at hit
     simp only [Nat.add_zero] at unit seven large
     by_cases h : p = 1000357
     · subst p; simp [scan, hit, unit, seven rfl] at ok
     by_cases g : p = 1002377
     · subst p; simp [scan, hit, unit, large rfl] at ok
     simp [scan, hit, unit, h, g] at ok
 | succ i ih =>
   cases r with
   | zero => omega
   | succ r =>
     have next : scan p d s t (k+1) (mul p a s) (mul p b t) r = true := by
       rw [scan] at ok
       split at ok
       · split at ok
         · exact ok
         · contradiction
       · exact ok
     rw [show k+i.succ = k+1+i by omega] at unit seven large
     exact ih (k+1) r _ _ next (by omega) unit seven large

theorem checked (p : Nat) (hp : p ∈ primes) : check p = true :=
 List.all_eq_true.mp verified.2 p hp
def width (p : Nat) := (p-1)/Nat.gcd (p-1) 240
theorem excluded (p i : Nat) (hp : p ∈ primes) (hi : i < width p)
 (hu : Nat.gcd i (width p) = 1)
 (hs : p = 1000357 → (4+240*i)%7 = 2)
 (hl : p = 1002377 → (4+240*i)%107 = 73) :
 negC p (step p (pw p A 240) (pw p A 4) i)
   (step p (pw p (B p) 240) (pw p (B p) 4) i) ≠ 4 := by
 have h := checked p hp
 simp only [check, Bool.and_eq_true] at h
 exact sound p (width p) _ _ i 0 _ _ _ h.2 hi
   (by simpa using hu) (by simpa using hs) (by simpa using hl)
#print axioms excluded
#print axioms sound
#print axioms checked
end PhaseAudit
