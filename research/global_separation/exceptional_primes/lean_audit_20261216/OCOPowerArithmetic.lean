import OCOCheckpointCore
namespace OCOCheckpoint

def mp (a m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | f+1, e =>
      let b := mp a m f (e/2)
      if e%2=0 then (b*b)%m else ((b*b)%m*a)%m

theorem mp_correct (a m f e : Nat) (he : e<2^f) :
    mp a m f e = a^e % m := by
  induction f generalizing e with
  | zero =>
    have H : e=0 := by simp at he; omega
    subst e
    rfl
  | succ f ih =>
    have H : e/2<2^f := by rw [Nat.pow_succ] at he; omega
    have D : e=e/2*2+e%2 := by omega
    have P : a^e=(a^(e/2))^2*a^(e%2) := by
      calc
        a^e = a^(e/2*2+e%2) := congrArg (fun x => a^x) D
        _ = _ := by rw [Nat.pow_add,Nat.pow_mul]
    by_cases h : e%2=0
    · simp only [mp, h, if_true, ih _ H]
      rw [P,h,Nat.pow_zero,Nat.mul_one,Nat.pow_succ,Nat.pow_one]
      exact (Nat.mul_mod _ _ _).symm
    · have h' : e%2=1 := by omega
      simp only [mp, h, if_false, ih _ H]
      rw [P,h',Nat.pow_one,Nat.pow_succ,Nat.pow_one]
      rw [← Nat.mul_mod (a^(e/2)) (a^(e/2)) m]
      rw [Nat.mul_mod ((a^(e/2)*a^(e/2))%m) a m,Nat.mod_mod, ← Nat.mul_mod (a^(e/2)*a^(e/2)) a m]

theorem square_lift (a b : Nat) (hb : b>0) (h : a%(2*b)=1) :
    a*a%(2*(2*b))=1 := by
  let t := a/(2*b)
  have E : a=1+2*b*t := by
    have H := Nat.mod_add_div a (2*b)
    rw [h] at H
    exact H.symm
  have E' : a*a=1+(2*(2*b))*(t+b*t*t) := by
    have C : (2*b*t)*(2*b*t)=(2*(2*b))*(b*t*t) := by ac_rfl
    have L : 2*b*t+2*b*t=(2*(2*b))*t := by
      rw [Nat.mul_assoc 2 (2*b) t, Nat.two_mul (2*b*t)]
    calc
      a*a = (1+2*b*t)*(1+2*b*t) := congrArg (fun x => x*x) E
      _ = 1+(2*b*t+2*b*t)+(2*b*t)*(2*b*t) := by
        simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega
      _ = _ := by rw [L,C,Nat.mul_add]; omega
  rw [E', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt]
  omega

theorem odd_period (p k : Nat) (h : p%2=1) :
    R (2^(k+1)) (p^(2^k)) 1 := by
  unfold R
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hb : 0<2^k := Nat.pow_pos (by decide)
    have H : (p^(2^k))%(2*2^k)=1 := by
      rw [Nat.pow_succ, Nat.mul_comm] at ih
      rw [Nat.mod_eq_of_lt (by omega : 1<2*2^k)] at ih
      exact ih
    have T := square_lift (p^(2^k)) (2^k) hb H
    rw [Nat.pow_succ 2 k, Nat.pow_mul, Nat.pow_succ, Nat.pow_one]
    have E : 2^(k+1+1)=2*(2*2^k) := by
      simp only [Nat.pow_succ]; omega
    rw [E, T,Nat.mod_eq_of_lt]
    omega

theorem inverse_witness {e k L : Nat} (h : e*k%L=1) :
    e*k=1+L*(e*k/L) := by
  have H := Nat.mod_add_div (e*k) L
  rw [h] at H
  exact H.symm

#print axioms mp_correct
#print axioms square_lift
#print axioms odd_period
#print axioms inverse_witness
end OCOCheckpoint
