import OCOPowerArithmetic
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
namespace OCOCheckpoint
def m : Nat := 2^664
def L : Nat := 2^663
def target : Nat := 70725074714391434491183996794821221626821424776714392518417082368663781847609874709031413594208604896053241816118149617537323014169632369088306520644709033893770213387201923104229010038232299433346063
def residual : Nat := 45137522513793428403025707376289009997011318974147718212200686889813305742597910353817823010520951037194351737234013944736303939855618517871438391508330688435479855557416669771707316823651561687452529

def invStep (e x : Nat) : Nat := (x*(L+2-(e*x)%L))%L
def inv (e : Nat) : Nat := ((List.range 10).foldl (fun x _ => invStep e x) 1)%L
def candidate (e : Nat) : Nat := mp target m 663 (inv e)
def check (e : Nat) : Bool :=
    if e%2=0 then true else decide
      (e*inv e%L=1 ∧
        (candidate e≤997 ∨ residual<candidate e ∨ residual%candidate e≠0))

theorem residual_pos : 0<residual := by decide
theorem residual_lt : residual<m := by native_decide
theorem period_pos : 0<L := by unfold L; exact Nat.pow_pos (by decide)
theorem inv_lt (e : Nat) : inv e<L := by
  unfold inv; exact Nat.mod_lt _ period_pos
theorem finite_check : (List.range 65537).all check=true := by native_decide

theorem sparse_exclusion (p e : Nat) (he : e<65537)
    (hoe : e%2=1) (hop : p%2=1) (hp : 997<p)
    (hd : p∣residual) (hc : R m (p^e) target) : False := by
  have E := List.all_eq_true.mp finite_check e (List.mem_range.mpr he)
  unfold check at E
  rw [if_neg (by omega : ¬e%2=0)] at E
  have H := of_decide_eq_true E
  have Hper : R m (p^L) 1 := odd_period p 663 hop
  have Hinv := inverse_witness H.1
  have C := sparse_candidate residual_pos residual_lt hd hc Hper Hinv
  have Eq : p=candidate e := by
    unfold candidate
    rw [mp_correct target m 663 (inv e) (inv_lt e)]
    exact C
  have Hle := Nat.le_of_dvd residual_pos hd
  have Hmod := Nat.dvd_iff_mod_eq_zero.mp hd
  rcases H.2 with H1|H2|H3
  · omega
  · omega
  · exact H3 (Eq ▸ Hmod)

theorem sparse_lower (p e : Nat) (hoe : e%2=1) (hop : p%2=1)
    (hp : 997<p) (hd : p∣residual) (hc : R m (p^e) target) :
    65537≤e := by
  by_cases H : 65537<=e
  · exact H
  · exact False.elim (sparse_exclusion p e (by omega) hoe hop hp hd hc)

#print axioms residual_pos
#print axioms residual_lt
#print axioms period_pos
#print axioms inv_lt
#print axioms finite_check
#print axioms sparse_exclusion
#print axioms sparse_lower
end OCOCheckpoint
