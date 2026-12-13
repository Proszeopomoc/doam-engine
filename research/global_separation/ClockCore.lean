import Lean
namespace DOAMClock

-- A deterministic state machine repeats forever after an exact return.
theorem state_period {S : Type} (state : Nat → S) (step : S → S)
    (hstep : ∀ n, state (n+1) = step (state n))
    (T L : Nat) (h : state (T+L) = state T) (k : Nat) :
    state (T+k+L) = state (T+k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have e : T+(k+1)+L = (T+k+L)+1 := by omega
    rw [e,hstep,← Nat.add_assoc T k 1,hstep,ih]

-- If b has an inverse modulo q, the linear congruence fixes one digit.
theorem digit_exists (a b inv q j : Int)
    (hq : 0 < q) (hi : b*inv = 1+q*j) :
    ∃ t : Int, 0 ≤ t ∧ t < q ∧ q ∣ a+b*t := by
  let t := (-a*inv)%q
  have ht := Int.emod_nonneg (-a*inv) (by omega : q ≠ 0)
  have hl := Int.emod_lt_of_pos (-a*inv) hq
  refine ⟨t,ht,hl,?_⟩
  have he : t + q*((-a*inv)/q) = -a*inv := Int.emod_add_mul_ediv _ _
  refine ⟨-a*j-b*((-a*inv)/q),?_⟩
  grind

theorem digit_unique (a b inv q j t s : Int)
    (hq : 0 < q) (hi : b*inv = 1+q*j)
    (ht0 : 0 ≤ t) (ht1 : t < q) (hs0 : 0 ≤ s) (hs1 : s < q)
    (ht : q ∣ a+b*t) (hs : q ∣ a+b*s) : t=s := by
  obtain ⟨u,hu⟩ := ht
  obtain ⟨v,hv⟩ := hs
  have hd : t-s = q*(inv*(u-v)-j*(t-s)) := by grind
  have hdv : q ∣ t-s := ⟨_,hd⟩
  have hlt : (t-s).natAbs < q.natAbs := by omega
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdv hlt
  omega

end DOAMClock
#print axioms DOAMClock.state_period
#print axioms DOAMClock.digit_exists
#print axioms DOAMClock.digit_unique

namespace DOAMClock

-- A zero in the old residue class must satisfy the next digit equation.
theorem zero_requires_digit (m q a b t h : Int) (hm : m ≠ 0)
    (hz : m*a + m*b*t + m*q*h = 0) : q ∣ a+b*t := by
  have H : m*(a+b*t+q*h)=0 := by grind
  have E : a+b*t+q*h=0 := by
    rcases Int.mul_eq_zero.mp H with H1 | H2
    · exact False.elim (hm H1)
    · exact H2
  exact ⟨-h,by grind⟩

end DOAMClock
#print axioms DOAMClock.zero_requires_digit
