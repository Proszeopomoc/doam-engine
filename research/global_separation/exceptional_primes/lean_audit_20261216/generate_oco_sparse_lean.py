from pathlib import Path
import json,re,sys,hashlib
sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
base=here.parent.parent
src=base/"ConcreteArchiveNative.lean"
text=src.read_text(encoding="utf-8-sig")
def literal(name):return int(re.search(r"^def "+name+r" : Nat := ([0-9]+)$",text,re.M)[1])
r,M=literal("r"),literal("M")
N=int(json.loads((base/"cofactor_sparse_results.json").read_text(encoding="utf-8-sig"))["sparse_j_equals_5_p_pow_e"]["unfactored_residual"])
m=2**664
assert M%(240*m)==0 and (r-4)%240==0
c=((r-4)//240)%m
assert c%32==15 and N<m
lean=r'''import OCOPowerArithmetic
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000
namespace OCOCheckpoint
def m : Nat := 2^664
def L : Nat := 2^663
def target : Nat := @C@
def residual : Nat := @N@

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
'''
lean=lean.replace("@C@",str(c)).replace("@N@",str(N))
(here/"OCOSparseFinite.lean").write_text(lean,encoding="utf8",newline="\n")
print("archive sha256",hashlib.sha256(src.read_bytes()).hexdigest(),"target bits",c.bit_length(),"residual bits",N.bit_length())
