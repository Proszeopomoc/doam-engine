import PolynomialEscapeCore

/-! Exact two-orbit escape from small bilinear cuts. No height theorem
is used. The result is not global nonvanishing. -/
namespace DOAMToricCut
open GlobalSeparation DOAMGaussianUpper DOAMPolynomialEscape
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

def minus (a b : G) : G := ⟨a.re-b.re,a.im-b.im⟩
def one : G := ⟨1,0⟩
def zero : G := ⟨0,0⟩
def Bez (a b : G) : Prop := ∃ r s : G, add (mul r a) (mul s b)=one

theorem bez_symm (a b : G) (h : Bez a b) : Bez b a := by
  obtain ⟨r,s,h⟩ := h
  refine ⟨s,r,?_⟩
  have E : add (mul s b) (mul r a)=add (mul r a) (mul s b) := by
    apply geq <;> simp [add] <;> omega
  rw [E,h]

theorem bez_product (a b c : G) (h : Bez a b) (j : Bez c b) :
    Bez (mul a c) b := by
  obtain ⟨r,s,hr⟩ := h
  obtain ⟨t,u,ht⟩ := j
  refine ⟨mul r t,add (add (mul (mul r a) u) (mul s (mul t c))) (mul (mul s u) b),?_⟩
  calc
    _ = mul (add (mul r a) (mul s b)) (add (mul t c) (mul u b)) := by
      apply geq <;> simp [add,mul] <;> grind
    _ = one := by rw [hr,ht]; rfl

theorem bez_pow (a b : G) (h : Bez a b) (n : Nat) : Bez (gp a n) b := by
  induction n with
  | zero => exact ⟨one,zero,by apply geq <;> simp [gp,one,zero,add,mul]⟩
  | succ n ih => exact bez_product _ _ _ ih h

theorem bez_both_powers (a b : G) (h : Bez a b) (n m : Nat) :
    Bez (gp a n) (gp b m) :=
  bez_symm _ _ (bez_pow _ _ (bez_symm _ _ (bez_pow _ _ h n)) m)

def X (n : Nat) : G := mul ⟨8,2⟩ (gp U n)
def D (n : Nat) : G := gp (conj U) n
def Y (n : Nat) : G := mul ⟨8,-2⟩ (gp V n)
def E (n : Nat) : G := gp (conj V) n

theorem x_den_bez (n : Nat) : Bez (X n) (D n) := by
  have h : Bez U (conj U) := ⟨⟨1,1⟩,⟨-1,0⟩,by decide⟩
  have j : Bez ⟨8,2⟩ (conj U) := ⟨⟨-1,0⟩,⟨4,-1⟩,by decide⟩
  exact bez_product _ _ _ (bez_symm _ _ (bez_pow _ _ (bez_symm _ _ j) n))
    (bez_both_powers _ _ h n n)

def row (a c x d : G) : G := add (mul a x) (mul c d)
def bilinear (a b c d x u y v : G) : G :=
  add (mul (row a c x u) y) (mul (row b d x u) v)
def boundary (x u y v : G) : G :=
  bilinear one one one ⟨68,0⟩ x u y v

theorem boundary_readout (k : Nat) :
    boundary (X (2*k)) (D (2*k)) (Y (2*k)) (E (2*k)) =
      ⟨2*(hard (2*k)-2*(k:Int)),0⟩ := by
  rw [hard_even]
  simp only [boundary,bilinear,row,X,D,Y,E,gp_conj_g,one]
  apply geq <;> simp [mul,add,conj,den] <;> grind

-- Eliminate y without division. At a hypothetical zero the RHS is
-- exactly the small linear term times the coefficient row.
theorem eliminate_row (a b c d x u y v : G) (q : Int)
    (hg : boundary x u y v=⟨q,0⟩)
    (hp : bilinear a b c d x u y v=zero) :
    ∃ w : G, mul v w=mul ⟨q,0⟩ (row a c x u) := by
  let w := minus (mul (row a c x u) (row one ⟨68,0⟩ x u))
    (mul (row one one x u) (row b d x u))
  refine ⟨w,?_⟩
  calc
    mul v w = minus (mul (row a c x u) (boundary x u y v))
        (mul (row one one x u) (bilinear a b c d x u y v)) := by
      dsimp [w,boundary,bilinear]
      apply geq <;> simp [minus,mul,add] <;> grind
    _ = _ := by rw [hg,hp]; apply geq <;> simp [minus,mul,zero] <;> grind

theorem N_zero (a : G) : N a=0 ↔ a=zero := by
  constructor
  · intro h
    have H := norm_cast a
    rw [h] at H
    have hr := sq_nonneg a.re
    have hi := sq_nonneg a.im
    simp only [norm] at H
    have hr0 : a.re*a.re=0 := by omega
    have hi0 : a.im*a.im=0 := by omega
    have hr' : a.re=0 := by
      rcases Int.mul_eq_zero.mp hr0 with h|h <;> exact h
    have hi' : a.im=0 := by
      rcases Int.mul_eq_zero.mp hi0 with h|h <;> exact h
    exact geq a zero hr' hi'
  · intro h
    rw [h]
    decide

theorem row_escape (a c x u : G) (hb : Bez x u) (hu : 0<N u)
    (ha : N a<N u) (hz : row a c x u=zero) : a=zero ∧ c=zero := by
  obtain ⟨r,s,hs⟩ := hb
  let z := minus (mul a s) (mul r c)
  have he : a=mul u z := by
    calc
      a = mul a one := by apply geq <;> simp [one,mul]
      _ = mul a (add (mul r x) (mul s u)) := by rw [hs]
      _ = add (mul r (row a c x u)) (mul u z) := by
        dsimp [z,row]
        apply geq <;> simp [minus,mul,add] <;> grind
      _ = _ := by rw [hz]; apply geq <;> simp [zero,mul,add]
  have H := congrArg N he
  rw [N_mul] at H
  have hz0 : N z=0 := by
    by_cases hn : N z=0
    · exact hn
    · have J := Nat.mul_le_mul_left (N u) (show 1≤N z by omega)
      simp only [Nat.mul_one] at J
      omega
  have haN : N a=0 := by rw [H,hz0,Nat.mul_zero]
  have ha0 : a=zero := (N_zero a).mp haN
  have hc0 : N c*N u=0 := by
    have H := congrArg N hz
    rw [ha0] at H
    have K : row zero c x u=mul c u := by
      apply geq <;> simp [row,zero,mul,add]
    rw [K,N_mul,show N zero=0 by decide] at H
    exact H
  have hc : N c=0 := (Nat.mul_eq_zero.mp hc0).resolve_right (by omega)
  exact ⟨ha0,(N_zero c).mp hc⟩

theorem orbit_norms (n : Nat) :
    N (X n)=68*5^n ∧ N (D n)=5^n ∧ N (E n)=13^n := by
  simp only [X,D,E,N_mul,N_gp,N_conj]
  rw [show N (⟨8,2⟩:G)=68 by decide,show N U=5 by decide,show N V=13 by decide]
  exact ⟨rfl,rfl,rfl⟩

theorem row_norm_bound (a c : G) (n B : Nat)
    (ha : N a≤B) (hc : N c≤B) :
    N (row a c (X n) (D n))≤138*B*5^n := by
  have ⟨hx,hu,_⟩ := orbit_norms n
  unfold row
  have H := N_add_bound (mul a (X n)) (mul c (D n))
  rw [N_mul,N_mul,hx,hu] at H
  have J := Nat.add_le_add (Nat.mul_le_mul_right (68*5^n) ha)
    (Nat.mul_le_mul_right (5^n) hc)
  exact Nat.le_trans H (by have K := Nat.mul_le_mul_left 2 J; grind)

theorem cut_margin (k : Nat) (hk : 1024≤k) :
    (4*k)^2*(138*2^k*5^(2*k)) < 13^(2*k) := by
  have h1 : k^2≤k^31 := Nat.pow_le_pow_right (by omega) (by decide)
  have h2 : (4*k)^2*138≤2^220*k^31 := by
    rw [Nat.mul_pow]
    have H := Nat.mul_le_mul (show 4^2*138≤2^220 by decide) h1
    grind
  have h3 := Nat.le_trans h2 (cf_abc_poly k hk)
  calc
    _ ≤ 2^k*2^k*5^(2*k) := by
      have H := Nat.mul_le_mul_right (2^k*5^(2*k)) h3
      grind
    _ = 10^(2*k) := by rw [← Nat.pow_add,show k+k=2*k by omega,← Nat.mul_pow]
    _ < _ := Nat.pow_lt_pow_left (by decide) (by omega)

theorem no_small_bilinear_cut (k : Nat) (hk : 1024≤k) (a b c d : G)
    (ha : N a≤2^k) (hb : N b≤2^k) (hc : N c≤2^k) (hd : N d≤2^k)
    (hz : hard (2*k)=0)
    (hcut : bilinear a b c d (X (2*k)) (D (2*k)) (Y (2*k)) (E (2*k))=zero) :
    a=zero ∧ b=zero ∧ c=zero ∧ d=zero := by
  have H := boundary_readout k
  rw [hz] at H
  have H' : boundary (X (2*k)) (D (2*k)) (Y (2*k)) (E (2*k))=⟨-(4*(k:Int)),0⟩ := by
    rw [H]; apply geq <;> simp <;> omega
  obtain ⟨w,hw⟩ := eliminate_row _ _ _ _ _ _ _ _ _ H' hcut
  have ⟨hx,hu,hv⟩ := orbit_norms (2*k)
  have hn := congrArg N hw
  rw [N_mul,N_mul,hv] at hn
  have Hq : N (⟨-(4*(k:Int)),0⟩:G)=(4*k)^2 := by
    unfold N norm
    simp [Int.natAbs_mul,Nat.pow_two]
  rw [Hq] at hn
  have Hrow := row_norm_bound a c (2*k) (2^k) ha hc
  have hm := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left ((4*k)^2) Hrow) (cut_margin k hk)
  have hw0 : N w=0 := by
    by_cases h : N w=0
    · exact h
    · have J := Nat.mul_le_mul_left (13^(2*k)) (show 1≤N w by omega)
      simp only [Nat.mul_one] at J
      omega
  have Hpos : 0<(4*k)^2 := Nat.pow_pos (by omega)
  have hr0 : N (row a c (X (2*k)) (D (2*k)))=0 := by
    rw [hw0,Nat.mul_zero] at hn
    exact (Nat.mul_eq_zero.mp hn.symm).resolve_left (by omega)
  have hrow := (N_zero _).mp hr0
  have hrow2 : row b d (X (2*k)) (D (2*k))=zero := by
    unfold bilinear at hcut
    rw [hrow] at hcut
    have H : mul (row b d (X (2*k)) (D (2*k))) (E (2*k))=zero := by
      have J : add (mul zero (Y (2*k))) (mul (row b d (X (2*k)) (D (2*k))) (E (2*k))) =
        mul (row b d (X (2*k)) (D (2*k))) (E (2*k)) := by
        apply geq <;> simp [zero,add,mul]
      rwa [J] at hcut
    have K := congrArg N H
    rw [N_mul,hv,show N zero=0 by decide] at K
    exact (N_zero _).mp ((Nat.mul_eq_zero.mp K).resolve_right (Nat.ne_of_gt (Nat.pow_pos (by decide))))
  have hsmall : 2^k<N (D (2*k)) := by
    rw [hu,Nat.pow_mul]
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have hupos : 0<N (D (2*k)) := by rw [hu]; exact Nat.pow_pos (by decide)
  obtain ⟨ha0,hc0⟩ := row_escape _ _ _ _ (x_den_bez _) hupos (Nat.lt_of_le_of_lt ha hsmall) hrow
  obtain ⟨hb0,hd0⟩ := row_escape _ _ _ _ (x_den_bez _) hupos (Nat.lt_of_le_of_lt hb hsmall) hrow2
  exact ⟨ha0,hb0,hc0,hd0⟩

end DOAMToricCut
#print axioms DOAMToricCut.bez_symm
#print axioms DOAMToricCut.bez_product
#print axioms DOAMToricCut.bez_pow
#print axioms DOAMToricCut.bez_both_powers
#print axioms DOAMToricCut.x_den_bez
#print axioms DOAMToricCut.boundary_readout
#print axioms DOAMToricCut.eliminate_row
#print axioms DOAMToricCut.N_zero
#print axioms DOAMToricCut.row_escape
#print axioms DOAMToricCut.orbit_norms
#print axioms DOAMToricCut.row_norm_bound
#print axioms DOAMToricCut.cut_margin
#print axioms DOAMToricCut.no_small_bilinear_cut
