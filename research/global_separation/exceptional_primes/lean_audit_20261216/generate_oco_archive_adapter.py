from pathlib import Path
import re,sys,hashlib
sys.set_int_max_str_digits(0)
here=Path(__file__).resolve().parent
src=here.parent.parent/"ConcreteArchiveNative.lean"
txt=src.read_text(encoding="utf-8-sig")
def literal(name):return int(re.search(r"^def "+name+r" : Nat := ([0-9]+)$",txt,re.M)[1])
r,M=literal("r"),literal("M")
assert M==2**4096*3**2048*5**4096*7**2048*13**4096
assert (r-4)%240==0 and M%(240*2**664)==0
lean=r'''import OCOSparseFinite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000
namespace OCOCheckpoint
def archiveR : Nat := @R@
def archiveM : Nat := 2^4096*3^2048*5^4096*7^2048*13^4096
theorem archive_multiple : archiveM%(240*m)=0 := by native_decide
theorem archive_residue : archiveR%(240*m)=4+240*target := by native_decide
theorem target_mod4 : target%4=3 := by decide
theorem modulus_factor : m=4*(2^662) := by native_decide

theorem archive_to_power (p e : Nat)
    (h : (4+240*p^e)%archiveM=archiveR) : R m (p^e) target := by
  have hd : 240*m∣archiveM := Nat.dvd_iff_mod_eq_zero.mpr archive_multiple
  have hM : archiveM=(240*m)*(archiveM/(240*m)) := by
    rw [Nat.mul_comm,Nat.div_mul_cancel hd]
  have H := congrArg (fun x : Nat => x%(240*m)) h
  rw [hM,Nat.mod_mul_right_mod,archive_residue] at H
  exact crt_divide rfl rfl rfl H (by decide)

theorem odd_exponent_from_target (p e : Nat) (hp : p%2=1)
    (hc : R m (p^e) target) : e%2=1 := by
  by_cases he : e%2=0
  · have heq : e=2*(e/2) := by omega
    have H : R 4 (p^2) 1 := odd_period p 1 hp
    have H' := r_pow H (e/2)
    simp only [← Nat.pow_mul,Nat.one_pow,← heq] at H'
    unfold R at hc H'
    have hc4 := congrArg (fun x : Nat => x%4) hc
    rw [modulus_factor,Nat.mod_mul_right_mod,Nat.mod_mul_right_mod,target_mod4] at hc4
    omega
  · omega

theorem sparse_lower_from_archive (p e : Nat) (hp : 997<p)
    (hop : p%2=1) (hd : p∣residual)
    (h : (4+240*p^e)%archiveM=archiveR) : 65537≤e := by
  have hc := archive_to_power p e h
  exact sparse_lower p e (odd_exponent_from_target p e hop hc) hop hp hd hc

#print axioms archive_multiple
#print axioms archive_residue
#print axioms target_mod4
#print axioms modulus_factor
#print axioms archive_to_power
#print axioms odd_exponent_from_target
#print axioms sparse_lower_from_archive
end OCOCheckpoint
'''
(here/"OCOArchiveAdapter.lean").write_text(lean.replace("@R@",str(r)),encoding="utf8",newline="\n")
print("archive sha256",hashlib.sha256(src.read_bytes()).hexdigest())
