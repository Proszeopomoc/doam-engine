import Lean
namespace OCOCheckpoint
def R (m a b : Nat) : Prop := a % m = b % m
theorem r_mul {m a b c d : Nat} (h : R m a b) (h' : R m c d) :
    R m (a*c) (b*d) := by
  unfold R at *
  rw [Nat.mul_mod a c m, Nat.mul_mod b d m, h, h']
theorem r_pow {m a b : Nat} (h : R m a b) (k : Nat) : R m (a^k) (b^k) := by
  unfold R at *
  rw [Nat.pow_mod a k m, Nat.pow_mod b k m, h]
theorem r_of_factor {m a b : Nat} (h : R (m*2) a b) : R m a b := by
  unfold R at *
  have h' := congrArg (fun x : Nat => x % m) h
  simpa only [Nat.mod_mul_right_mod] using h'
theorem r_small {m a b : Nat} (ha : a<m) (hb : b<m) (h : R m a b) : a=b := by
  simpa only [R,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using h
theorem inverse_power {m p c e k L t : Nat}
    (h : R m (p^e) c) (hp : R m (p^L) 1)
    (hi : e*k = 1+L*t) : R m p (c^k) := by
  have H := r_pow h k
  rw [← Nat.pow_mul,hi,Nat.pow_add,Nat.pow_mul,Nat.pow_one] at H
  have T := r_mul (show R m p p from rfl) (r_pow hp t)
  simp only [Nat.one_pow,Nat.mul_one] at T
  exact Eq.trans (Eq.symm T) H
theorem crt_divide {n r M k p c K : Nat} (hn : n = 4+k*p)
    (hr : r = 4+k*c) (hm : M=k*K)
    (h : n % M=r) (hk : k>0) : R K p c := by
  have H := Nat.mod_add_div n M
  rw [h,hn,hr,hm,Nat.mul_assoc] at H
  have H' : k*p=k*(c+K*(n/(k*K))) := by
    rw [hn,Nat.mul_add]; omega
  have E := Nat.eq_of_mul_eq_mul_left hk H'
  unfold R
  rw [E,Nat.add_mod]
  simp
theorem bound_factor {p N : Nat} (hN : 0<N) (h : p∣N) : p≤N :=
  Nat.le_of_dvd hN h
theorem sparse_candidate {m p N c e k L t : Nat}
    (hN : 0<N) (hm : N<m) (hd : p∣N)
    (h : R m (p^e) c) (hp : R m (p^L) 1)
    (hi : e*k=1+L*t) : p=c^k % m := by
  have H := inverse_power h hp hi
  unfold R at H
  rwa [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_dvd hN hd) hm)] at H
theorem cofactor_bound {s C U B L : Nat}
    (_hs : 0<s) (hC : C≤B) (hj : L≤s*C*U) : L≤s*B*U :=
  Nat.le_trans hj (Nat.mul_le_mul_right U (Nat.mul_le_mul_left s hC))
theorem index_exclusion {s C N E L : Nat}
    (h : C∣N^E) (hN : 0<N^E) (hlo : L≤4+48*(s*C))
    (hhi : 4+48*(s*N^E)<L) : False := by
  have hC := Nat.le_of_dvd hN h
  have H := Nat.mul_le_mul_left 48 (Nat.mul_le_mul_left s hC)
  omega
theorem unique_exponent {m e f B : Nat} (he : e<B) (hf : f<B)
    (hB : B≤m) (h : R m e f) : e=f :=
  r_small (Nat.lt_of_lt_of_le he hB) (Nat.lt_of_lt_of_le hf hB) h
theorem cross_product {m h p q c k : Nat}
    (H : R m (h*p*q) c) (Hk : R m (k*(h*p)) 1) : R m q (k*c) := by
  have T := r_mul (show R m k k from rfl) H
  have V := r_mul Hk (show R m q q from rfl)
  rw [Nat.mul_assoc] at V
  simp only [Nat.one_mul] at V
  exact Eq.trans (Eq.symm V) T
#print axioms r_mul
#print axioms r_pow
#print axioms r_of_factor
#print axioms r_small
#print axioms inverse_power
#print axioms crt_divide
#print axioms bound_factor
#print axioms sparse_candidate
#print axioms cofactor_bound
#print axioms index_exclusion
#print axioms unique_exponent
#print axioms cross_product
end OCOCheckpoint
