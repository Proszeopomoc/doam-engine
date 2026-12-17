import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring

namespace ContactSmithBridge
open Matrix
set_option autoImplicit false
variable {R : Type*} [CommRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- A scalar annihilator of the cokernel divides no less than each
-- eigenvalue with a unit-normalized eigenvector.
theorem eigenvalue_dvd_scalar (M B : Matrix ι ι R) (v : ι → R)
    (s lam : R) (i : ι)
    (hB : B * M = s • (1 : Matrix ι ι R))
    (hv : M.mulVec v = lam • v) (hi : v i = 1) : lam ∣ s := by
  have H : B.mulVec (M.mulVec v) = (B * M).mulVec v :=
    Matrix.mulVec_mulVec v B M
  rw [hv, hB, Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.one_mulVec] at H
  have h := congrFun H i
  simp [hi] at h
  exact ⟨B.mulVec v i, h.symm⟩

-- For a diagonal matrix the divisibility conditions are both necessary
-- and sufficient, including all zero diagonal entries.
theorem diagonal_annihilator (lam : ι → R) (s : R) :
    (∃ B : Matrix ι ι R, B * diagonal lam = s • (1 : Matrix ι ι R)) ↔
      ∀ i, lam i ∣ s := by
  constructor
  · rintro ⟨B,hB⟩ i
    have H := congrFun (congrFun hB i) i
    exact ⟨B i i, by simpa [Matrix.mul_diagonal, mul_comm] using H.symm⟩
  · intro h
    classical
    choose b hb using h
    refine ⟨diagonal b, ?_⟩
    ext i j
    by_cases hij : i = j
    · subst j
      simpa [Matrix.diagonal_mul_diagonal, mul_comm] using (hb i).symm
    · rw [Matrix.diagonal_mul_diagonal]
      simp [hij]

-- Changing basis by mutually inverse matrices preserves the annihilator
-- ideal. Consequently an evaluation diagonalization preserves the
-- maximum local depth, not the sum of depths.
theorem conjugate_annihilator (M V W : Matrix ι ι R) (lam : ι → R) (s : R)
    (hVW : V * W = 1) (hWV : W * V = 1)
    (hM : M = V * diagonal lam * W) :
    (∃ B : Matrix ι ι R, B * M = s • (1 : Matrix ι ι R)) ↔
      ∀ i, lam i ∣ s := by
  rw [← diagonal_annihilator lam s]
  constructor
  · rintro ⟨B,hB⟩
    refine ⟨W * B * V, ?_⟩
    have hMV : M * V = V * diagonal lam := by
      rw [hM, mul_assoc (V * diagonal lam), hWV, mul_one]
    calc
      W * B * V * diagonal lam = W * B * (V * diagonal lam) := by rw [mul_assoc]
      _ = W * B * (M * V) := by rw [hMV]
      _ = W * (B * M) * V := by simp only [mul_assoc]
      _ = s • (1 : Matrix ι ι R) := by rw [hB, Matrix.mul_smul, Matrix.smul_mul, mul_one, hWV]
  · rintro ⟨B,hB⟩
    refine ⟨V * B * W, ?_⟩
    have hWM : W * M = diagonal lam * W := by
      rw [hM, ← mul_assoc W (V * diagonal lam), ← mul_assoc W V, hWV, one_mul]
    calc
      V * B * W * M = V * B * (W * M) := by rw [mul_assoc]
      _ = V * B * (diagonal lam * W) := by rw [hWM]
      _ = V * (B * diagonal lam) * W := by simp only [mul_assoc]
      _ = s • (1 : Matrix ι ι R) := by rw [hB, Matrix.mul_smul, Matrix.smul_mul, mul_one, hVW]

#print axioms eigenvalue_dvd_scalar
#print axioms diagonal_annihilator
#print axioms conjugate_annihilator
end ContactSmithBridge
