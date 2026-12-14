import Mathlib.RingTheory.Trace.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.FieldTheory.AlgebraicClosure
import FinitePrefixCore
import FastModCore
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Topology.MetricSpace.Contracting

/-! Galois bridge for the rational-zero obstruction.
The cyclotomic-field instantiation and p-adic interpolation remain separate. -/
noncomputable section
open scoped BigOperators ComplexConjugate
namespace DOAMGalois

-- A radical outside the base field has zero trace when all its
-- root-of-unity quotients lie in the base.
theorem trace_zero_of_radical
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (x : E) (hx : x ≠ 0) (m : ℕ) (a : K)
    (hp : x^m = algebraMap K E a)
    (hroots : ∀ z : E, z^m=1 → z ∈ Set.range (algebraMap K E))
    (hn : x ∉ Set.range (algebraMap K E)) :
    Algebra.trace K E x = 0 := by
  classical
  have hnfix : ¬ ∀ σ : E ≃ₐ[K] E, σ x=x :=
    fun h => hn ((IsGalois.mem_range_algebraMap_iff_fixed x).mpr h)
  obtain ⟨σ,hσ⟩ := not_forall.mp hnfix
  have hquot : (σ x / x)^m=1 := by
    rw [div_pow, ← map_pow, hp, σ.commutes, div_self]
    rw [← hp]
    exact pow_ne_zero m hx
  obtain ⟨c,hc⟩ := hroots _ hquot
  have hcne : c ≠ 1 := by
    intro he
    apply hσ
    rw [he,map_one] at hc
    exact ((div_eq_iff hx).mp hc.symm).trans (one_mul x)
  have heig : σ x = c • x := by
    rw [Algebra.smul_def,hc,div_mul_cancel₀ _ hx]
  have H := Algebra.trace_eq_of_algEquiv σ x
  rw [heig,map_smul,smul_eq_mul] at H
  have H0 : (c-1)*Algebra.trace K E x=0 := by
    rw [sub_mul,one_mul,H,sub_self]
  exact (mul_eq_zero.mp H0).resolve_left (sub_ne_zero.mpr hcne)

-- Sum of radical terms cannot cancel a nonzero base-field term.
theorem no_base_cancellation
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    [CharZero K] [FiniteDimensional K E]
    {ι : Type*} [Fintype ι] (a : K) (ha : a ≠ 0)
    (coeff : ι → K) (x : ι → E)
    (htrace : ∀ i, Algebra.trace K E (x i)=0) :
    algebraMap K E a + ∑ i, algebraMap K E (coeff i)*x i ≠ 0 := by
  classical
  intro hz
  have ht (i : ι) :
      Algebra.trace K E (algebraMap K E (coeff i)*x i)=0 := by
    rw [← Algebra.smul_def,map_smul,htrace,smul_zero]
  have H := congrArg (Algebra.trace K E) hz
  simp only [map_add,map_sum,ht,Finset.sum_const_zero,add_zero,map_zero,
    Algebra.trace_algebraMap,nsmul_eq_mul] at H
  have hd : (Module.finrank K E : K) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos : 0 < Module.finrank K E).ne'
  exact ha ((mul_eq_zero.mp H).resolve_left hd)

-- A shorter alternative to the prime-by-prime Eisenstein argument:
-- in an abelian number field every automorphism commutes with complex
-- conjugation. If a positive complex squared norm has rational mth
-- power, it is fixed by all automorphisms, hence itself rational.
theorem norm_rational_of_pow
    {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [IsGalois ℚ E] (emb : E →+* ℂ) (c : E ≃ₐ[ℚ] E)
    (hc : ∀ x, emb (c x)=conj (emb x))
    (hcomm : ∀ (σ : E ≃ₐ[ℚ] E) x, σ (c x)=c (σ x))
    (x : E) (m : ℕ) (hm : 0<m) (q : ℚ)
    (hp : (x*c x)^m=algebraMap ℚ E q) :
    x*c x ∈ Set.range (algebraMap ℚ E) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  have hσ : (σ (x*c x))^m=algebraMap ℚ E q := by
    rw [← map_pow,hp,σ.commutes]
  have hpos : emb (x*c x) = ((‖emb x‖^2 : ℝ) : ℂ) := by
    rw [map_mul,hc,Complex.mul_conj']
    exact (Complex.ofReal_pow _ _).symm
  have hposσ : emb (σ (x*c x)) = ((‖emb (σ x)‖^2 : ℝ) : ℂ) := by
    rw [map_mul,hcomm,map_mul,hc,Complex.mul_conj']
    exact (Complex.ofReal_pow _ _).symm
  have H := congrArg emb (hσ.trans hp.symm)
  simp only [map_pow,hpos,hposσ] at H
  have Hreal : (‖emb (σ x)‖^2)^m=(‖emb x‖^2)^m := by exact_mod_cast H
  have he := (pow_left_inj₀ (sq_nonneg ‖emb (σ x)‖)
    (sq_nonneg ‖emb x‖) hm.ne').mp Hreal
  apply emb.injective
  rw [hposσ,hpos,he]

theorem val65 : padicValRat 5 (65:ℚ)=1 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h13 : padicValRat 5 (13:ℚ)=0 := by
    rw [show (13:ℚ)=(13:ℕ) by norm_num,padicValRat.of_nat]
    exact_mod_cast (padicValNat.eq_zero_of_not_dvd (p:=5) (n:=13) (by decide))
  have h5 : padicValRat 5 (5:ℚ)=1 := by
    simpa only [Nat.cast_ofNat] using (padicValRat.self (p:=5) (by decide))
  rw [show (65:ℚ)=5*13 by norm_num,padicValRat.mul (by norm_num) (by norm_num),
    h5,h13,add_zero]

-- Apply the 5-adic valuation to the rational norm. The extra 48
-- from the interpolation cancels, including signed exponents A.
theorem rational_norm_denominator (r : ℚ) (A : ℤ) (B : ℕ)
    (hp : r^(48*B)=(65:ℚ)^(48*A)) : (B:ℤ) ∣ A := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have H := congrArg (padicValRat 5) hp
  rw [padicValRat.pow,padicValRat.zpow,val65,mul_one] at H
  push_cast at H
  rw [mul_assoc] at H
  exact ⟨padicValRat 5 r,by omega⟩

theorem abelian_norm_denominator
    {E : Type*} [Field E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    [IsGalois ℚ E] (emb : E →+* ℂ) (c : E ≃ₐ[ℚ] E)
    (hc : ∀ x, emb (c x)=conj (emb x))
    (hcomm : ∀ (σ : E ≃ₐ[ℚ] E) x, σ (c x)=c (σ x))
    (x : E) (A : ℤ) (B : ℕ) (hB : 0<B)
    (hp : (x*c x)^(48*B)=algebraMap ℚ E ((65:ℚ)^(48*A))) :
    (B:ℤ) ∣ A := by
  obtain ⟨r,hr⟩ := norm_rational_of_pow emb c hc hcomm x (48*B)
    (Nat.mul_pos (by decide) hB) _ hp
  apply rational_norm_denominator r A B
  apply (algebraMap ℚ E).injective
  rw [map_pow,hr,hp]

end DOAMGalois
#print axioms DOAMGalois.trace_zero_of_radical
#print axioms DOAMGalois.no_base_cancellation
#print axioms DOAMGalois.norm_rational_of_pow
#print axioms DOAMGalois.val65
#print axioms DOAMGalois.rational_norm_denominator
#print axioms DOAMGalois.abelian_norm_denominator

namespace DOAMGalois

-- Both components in a single theorem. K is the cyclotomic base,
-- E the splitting field. The power and roots-of-unity assumptions
-- express precisely the remaining interpolation/cyclotomic interface.
theorem no_nonintegral_radical_relation
    {K E : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [FiniteDimensional ℚ K] [IsGalois ℚ K]
    [Field E] [Algebra K E] [FiniteDimensional K E] [IsGalois K E]
    (emb : K →+* ℂ) (c : K ≃ₐ[ℚ] K)
    (hc : ∀ x, emb (c x)=conj (emb x))
    (hcomm : ∀ (σ : K ≃ₐ[ℚ] K) x, σ (c x)=c (σ x))
    (A : ℤ) (B : ℕ) (hB : 0<B) (hdiv : ¬ (B:ℤ) ∣ A)
    {ι : Type*} [Fintype ι]
    (a : K) (ha : a ≠ 0) (coeff lam : ι → K) (x : ι → E)
    (hx : ∀ i, x i ≠ 0)
    (hnorm : ∀ i, lam i * c (lam i) = algebraMap ℚ K 65)
    (hpow : ∀ i, (x i)^(48*B)=algebraMap K E ((lam i)^(48*A)))
    (hroots : ∀ z : E, z^(48*B)=1 → z ∈ Set.range (algebraMap K E)) :
    algebraMap K E a + ∑ i, algebraMap K E (coeff i)*x i ≠ 0 := by
  apply no_base_cancellation a ha coeff x
  intro i
  apply trace_zero_of_radical (x i) (hx i) (48*B) ((lam i)^(48*A)) (hpow i) hroots
  intro hmem
  obtain ⟨r,hr⟩ := hmem
  have H : r^(48*B)=(lam i)^(48*A) := by
    apply (algebraMap K E).injective
    rw [map_pow,hr,hpow]
  have Hc0 : (c r)^(48*B)=c ((lam i)^(48*A)) := by
    simpa only [map_pow] using congrArg (fun y : K => c y) H
  have Hc : (c r)^(48*B)=(c (lam i))^(48*A) := by
    calc
      (c r)^(48*B) = c ((lam i)^(48*A)) := Hc0
      _ = (c (lam i))^(48*A) := by
        first
        | exact map_zpow₀ c (lam i) (48*A)
        | exact map_zpow₀ c.toRingEquiv.toRingHom (lam i) (48*A)
        | exact map_zpow c.toRingEquiv.toRingHom (lam i) (48*A)
  have Hn : (r*c r)^(48*B) = algebraMap ℚ K ((65:ℚ)^(48*A)) := by
    rw [mul_pow,H,Hc,← mul_zpow,hnorm]
    first
    | exact (map_zpow₀ (algebraMap ℚ K) (65:ℚ) (48*A)).symm
    | exact (map_zpow (algebraMap ℚ K) (65:ℚ) (48*A)).symm
  exact hdiv (abelian_norm_denominator emb c hc hcomm r A B hB Hn)

end DOAMGalois
#print axioms DOAMGalois.no_nonintegral_radical_relation


namespace DOAMGalois

-- The actual four roots and coefficients of the hard order-six recurrence.
def hardLambda {K : Type*} [Field K] (i : K) : Fin 4 → K :=
  ![8+i, 8-i, -4+7*i, -4-7*i]

def hardCoeff {K : Type*} [Field K] (i : K) : Fin 4 → K :=
  ![34, 34, 4+i, 4-i]

theorem hard_lambda_norm {K : Type*} [Field K] [Algebra ℚ K]
    (emb : K →+* ℂ) (c : K ≃ₐ[ℚ] K)
    (hc : ∀ t, emb (c t) = conj (emb t)) (i : K)
    (hi : emb i = Complex.I) (j : Fin 4) :
    hardLambda i j * c (hardLambda i j) = algebraMap ℚ K 65 := by
  have hiSq : i^2 = -1 := by
    apply emb.injective
    rw [map_pow,hi,Complex.I_sq,map_neg,map_one]
  have hiConj : c i = -i := by
    apply emb.injective
    simp [hc,hi]
  have hc4 : c (4 : K) = 4 := by
    exact map_ofNat c 4
  have hc7 : c (7 : K) = 7 := by
    exact map_ofNat c 7
  have hc8 : c (8 : K) = 8 := by
    exact map_ofNat c 8
  fin_cases j <;> simp [hardLambda,hiConj,hc4,hc7,hc8] <;>
    first
    | linear_combination -hiSq
    | linear_combination -49 * hiSq

-- Every mth root of unity in any extension lies in a cyclotomic base.
theorem cyclotomic_roots_in_range
    {K E : Type*} [Field K] [Algebra ℚ K] [Field E] [Algebra K E]
    (m : ℕ) (hm : 0 < m) [IsCyclotomicExtension {m} ℚ K] :
    ∀ z : E, z^m = 1 → z ∈ Set.range (algebraMap K E) := by
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨ζ,hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ K
    (show m ∈ ({m} : Set ℕ) by simp) hm.ne'
  intro z hz
  obtain ⟨k, _, hk⟩ := (hζ.map_of_injective (algebraMap K E).injective).eq_pow_of_pow_eq_one hz
  exact ⟨ζ^k, by rw [map_pow]; first | exact hk | exact hk.symm⟩

-- Specialization: the actual coefficients, the rational linear term,
-- the common norm, and all roots of unity are now tied to the recurrence.
-- Remaining inputs are a cyclotomic base with its conjugate embedding
-- and algebraic interpolation values satisfying the power identities.
theorem hard_no_nonintegral_cyclotomic_relation
    {K E : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [FiniteDimensional ℚ K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (A : ℤ) (B : ℕ) (hB : 0 < B) (hdiv : ¬ (B:ℤ) ∣ A)
    [IsCyclotomicExtension {48*B} ℚ K]
    (emb : K →+* ℂ) (c : K ≃ₐ[ℚ] K)
    (hc : ∀ t, emb (c t) = conj (emb t))
    (i : K) (hi : emb i = Complex.I) (x : Fin 4 → E)
    (hx : ∀ j, x j ≠ 0)
    (hpow : ∀ j, (x j)^(48*B) =
      algebraMap K E ((hardLambda i j)^(48*A))) :
    algebraMap K E (algebraMap ℚ K ((A:ℚ)/(B:ℚ))) +
      ∑ j, algebraMap K E (hardCoeff i j) * x j ≠ 0 := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {48*B} ℚ K
  have hcomm (σ : K ≃ₐ[ℚ] K) (t : K) : σ (c t) = c (σ t) := by
    have hmul : σ * c = c * σ := by
      obtain ⟨⟨h⟩⟩ := IsCyclotomicExtension.isMulCommutative {48*B} ℚ K
      exact h σ c
    exact congrArg (fun f : K ≃ₐ[ℚ] K => f t) hmul
  have hA : A ≠ 0 := by
    intro h
    apply hdiv
    rw [h]
    exact dvd_zero _
  have hAq : (A:ℚ) ≠ 0 := by exact_mod_cast hA
  have hBq : (B:ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have ha : algebraMap ℚ K ((A:ℚ)/(B:ℚ)) ≠ 0 :=
    by
      intro hz
      apply div_ne_zero hAq hBq
      apply (algebraMap ℚ K).injective
      simpa only [map_zero] using hz
  exact no_nonintegral_radical_relation emb c hc hcomm A B hB hdiv
    _ ha (hardCoeff i) (hardLambda i) x hx
    (hard_lambda_norm emb c hc i hi) hpow
    (cyclotomic_roots_in_range (48*B) (Nat.mul_pos (by decide) hB))

end DOAMGalois
#print axioms DOAMGalois.hard_lambda_norm
#print axioms DOAMGalois.cyclotomic_roots_in_range
#print axioms DOAMGalois.hard_no_nonintegral_cyclotomic_relation


namespace DOAMGalois

-- Construct the conjugation automorphism from normality and a complex embedding.
theorem exists_complex_conjugation
    {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    [IsGalois ℚ K] :
    ∃ (emb : K →+* ℂ) (c : K ≃ₐ[ℚ] K),
      ∀ t, emb (c t) = conj (emb t) := by
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  letI : Algebra K ℂ := f.toRingHom.toAlgebra
  letI : IsScalarTower ℚ K ℂ := IsScalarTower.of_algebraMap_eq
    (fun q => (f.commutes q).symm)
  let g : ℂ ≃ₐ[ℚ] ℂ := Complex.conjAe.restrictScalars ℚ
  let c : K ≃ₐ[ℚ] K := g.restrictNormal K
  refine ⟨f.toRingHom, c, ?_⟩
  intro t
  exact g.restrictNormal_commutes K t

-- The cyclotomic base contains a preimage of the imaginary unit
-- because 4 divides 48B.
theorem exists_hard_cyclotomic_embedding
    {K : Type*} [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]
    (B : ℕ) (hB : 0 < B) [IsCyclotomicExtension {48*B} ℚ K] :
    ∃ (emb : K →+* ℂ) (c : K ≃ₐ[ℚ] K) (i : K),
      (∀ t, emb (c t) = conj (emb t)) ∧ emb i = Complex.I := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {48*B} ℚ K
  obtain ⟨emb, c, hc⟩ := exists_complex_conjugation (K:=K)
  letI : Algebra K ℂ := emb.toAlgebra
  have h4 : Complex.I ^ 4 = 1 := by
    rw [show (4:ℕ) = 2*2 by decide, pow_mul, Complex.I_sq]
    norm_num
  have hp : Complex.I ^ (48*B) = 1 := by
    rw [show 48*B = 4*(12*B) by omega, pow_mul, h4, one_pow]
  obtain ⟨i,hi⟩ := cyclotomic_roots_in_range (K:=K) (E:=ℂ)
    (48*B) (Nat.mul_pos (by decide) hB) Complex.I hp
  exact ⟨emb,c,i,hc,hi⟩

-- Either choice of square root of -1 can be sent to Complex.I.
-- Hence the obstruction is independent of the chosen Gaussian orientation.
theorem hard_no_nonintegral_without_embedding
    {K E : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [FiniteDimensional ℚ K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E]
    (A : ℤ) (B : ℕ) (hB : 0 < B) (hdiv : ¬ (B:ℤ) ∣ A)
    [IsCyclotomicExtension {48*B} ℚ K]
    (i : K) (hi : i^2 = -1) (x : Fin 4 → E)
    (hx : ∀ j, x j ≠ 0)
    (hpow : ∀ j, (x j)^(48*B) =
      algebraMap K E ((hardLambda i j)^(48*A))) :
    algebraMap K E (algebraMap ℚ K ((A:ℚ)/(B:ℚ))) +
      ∑ j, algebraMap K E (hardCoeff i j) * x j ≠ 0 := by
  letI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {48*B} ℚ K
  obtain ⟨emb,c,hc⟩ := exists_complex_conjugation (K:=K)
  have he : (emb i)^2 = -1 := by
    rw [← map_pow,hi,map_neg,map_one]
  have hz : (emb i - Complex.I)*(emb i + Complex.I) = 0 := by
    calc
      _ = (emb i)^2 - Complex.I^2 := by ring
      _ = 0 := by rw [he,Complex.I_sq,sub_self]
  rcases mul_eq_zero.mp hz with h | h
  · exact hard_no_nonintegral_cyclotomic_relation A B hB hdiv
      emb c hc i (sub_eq_zero.mp h) x hx hpow
  · have hn : emb i = -Complex.I := eq_neg_of_add_eq_zero_left h
    let emb' : K →+* ℂ := (starRingEnd ℂ).comp emb
    have hc' (t : K) : emb' (c t) = conj (emb' t) := by
      change conj (emb (c t)) = conj (conj (emb t))
      rw [hc]
    have hi' : emb' i = Complex.I := by
      change conj (emb i) = Complex.I
      simp [hn]
    exact hard_no_nonintegral_cyclotomic_relation A B hB hdiv
      emb' c hc' i hi' x hx hpow

end DOAMGalois
#print axioms DOAMGalois.exists_complex_conjugation
#print axioms DOAMGalois.exists_hard_cyclotomic_embedding
#print axioms DOAMGalois.hard_no_nonintegral_without_embedding


namespace DOAMGalois

open Filter Topology
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Mahler binomial interpolation of a principal unit, in any complete
-- nonarchimedean normed field over the 7-adic integers.
noncomputable def principalInterp
    {L : Type*} [NormedField L] [Algebra ℤ_[7] L]
    [IsBoundedSMul ℤ_[7] L] (q : L) : C(ℤ_[7], L) :=
  PadicInt.mahlerSeries (fun n : ℕ => (q-1)^n)

theorem principalInterp_nat
    {L : Type*} [NormedField L] [Algebra ℤ_[7] L]
    [IsBoundedSMul ℤ_[7] L] [IsUltrametricDist L] [CompleteSpace L]
    (q : L) (hq : ‖q-1‖ < 1) (n : ℕ) :
    principalInterp q (n : ℤ_[7]) = q^n := by
  have ht : Tendsto (fun k : ℕ => (q-1)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
  rw [principalInterp, PadicInt.mahlerSeries_apply_nat ht (le_refl n)]
  calc
    (∑ k ∈ Finset.range (n+1), n.choose k • (q-1)^k) =
        (q-1+1)^n := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro k hk
      simp [nsmul_eq_mul, mul_comm]
    _ = q^n := by rw [sub_add_cancel]

-- Dense natural numbers uniquely determine the continuous multiplicative
-- interpolation. No p-adic logarithm or exponential identity is assumed.
theorem interp_add
    {L : Type*} [NormedField L]
    (q : L) (f : C(ℤ_[7], L))
    (hf : ∀ n : ℕ, f (n : ℤ_[7]) = q^n) (x y : ℤ_[7]) :
    f (x+y) = f x * f y := by
  refine PadicInt.denseRange_natCast.induction_on x ?_ ?_
  · exact isClosed_eq (f.continuous.comp (continuous_id.add continuous_const))
      (f.continuous.mul continuous_const)
  · intro n
    refine PadicInt.denseRange_natCast.induction_on y ?_ ?_
    · exact isClosed_eq (f.continuous.comp (continuous_const.add continuous_id))
        (continuous_const.mul f.continuous)
    · intro m
      rw [← Nat.cast_add, hf, hf, hf, pow_add]

theorem interp_mul_nat
    {L : Type*} [NormedField L]
    (q : L) (f : C(ℤ_[7], L))
    (hf : ∀ n : ℕ, f (n : ℤ_[7]) = q^n) (n : ℕ) (x : ℤ_[7]) :
    f ((n : ℤ_[7])*x) = (f x)^n := by
  induction n with
  | zero =>
    simpa using hf 0
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,interp_add q f hf,ih,pow_succ]

theorem interp_int
    {L : Type*} [NormedField L]
    (q : L) (f : C(ℤ_[7], L))
    (hf : ∀ n : ℕ, f (n : ℤ_[7]) = q^n) (A : ℤ) :
    f (A : ℤ_[7]) = q^A := by
  have h0 : f 0 = 1 := by simpa using hf 0
  have hneg (x : ℤ_[7]) : f (-x) = (f x)⁻¹ := by
    have H := interp_add q f hf (-x) x
    rw [neg_add_cancel,h0] at H
    have hn : f x ≠ 0 := by
      intro h
      rw [h,mul_zero] at H
      exact one_ne_zero H
    calc
      f (-x) = f (-x) * (f x * (f x)⁻¹) := by rw [mul_inv_cancel₀ hn,mul_one]
      _ = (f x)⁻¹ := by rw [← mul_assoc,← H,one_mul]
  cases A with
  | ofNat n => simpa using hf n
  | negSucc n =>
    change f (-(↑(n+1) : ℤ_[7])) = q^(-((n+1:ℕ):ℤ))
    rw [hneg,hf,zpow_neg,zpow_natCast]

-- If x = 4+48*alpha is the rational number A/B, clear the denominator
-- in the actual 7-adic integers, not merely in a formal exponent ring.
theorem hard_rational_index
    (α : ℤ_[7]) (A : ℤ) (B : ℕ) (hB : 0 < B)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (A:ℚ_[7])/(B:ℚ_[7])) :
    ((4*B : ℕ) : ℤ_[7]) + ((48*B : ℕ) : ℤ_[7])*α = (A:ℤ_[7]) := by
  have hBq : (B:ℚ_[7]) ≠ 0 := by exact_mod_cast hB.ne'
  have H := (eq_div_iff hBq).mp h
  apply Subtype.coe_injective
  simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_natCast,
    PadicInt.coe_intCast, Nat.cast_mul, Nat.cast_ofNat]
  calc
    (4:ℚ_[7]) * (B:ℚ_[7]) + (48:ℚ_[7]) * (B:ℚ_[7]) * (α:ℚ_[7]) =
        (4 + 48*(α:ℚ_[7]))*(B:ℚ_[7]) := by ring
    _ = (A:ℚ_[7]) := H

-- The exact identity needed by the already verified Galois obstruction.
theorem hard_interp_power
    {L : Type*} [NormedField L] (lam : L)
    (f : C(ℤ_[7], L))
    (hf : ∀ n : ℕ, f (n : ℤ_[7]) = (lam^48)^n)
    (α : ℤ_[7]) (A : ℤ) (B : ℕ)
    (hidx : ((4*B : ℕ) : ℤ_[7]) + ((48*B : ℕ) : ℤ_[7])*α = (A:ℤ_[7])) :
    (lam^4 * f α)^(48*B) = lam^(48*A) := by
  calc
    _ = (lam^48)^(4*B) * (f α)^(48*B) := by
      rw [mul_pow]
      have hp : (lam^4)^(48*B) = (lam^48)^(4*B) := by
        rw [← pow_mul,← pow_mul]
        congr 1
        omega
      rw [hp]
    _ = f ((4*B : ℕ) : ℤ_[7]) * f (((48*B : ℕ) : ℤ_[7])*α) := by
      rw [hf,interp_mul_nat (lam^48) f hf]
    _ = f (((4*B : ℕ) : ℤ_[7]) + ((48*B : ℕ) : ℤ_[7])*α) :=
      (interp_add (lam^48) f hf _ _).symm
    _ = (lam^48)^A := by rw [hidx,interp_int (lam^48) f hf]
    _ = lam^(48*A) := by
      rw [show lam^ (48:ℕ) = lam^(48:ℤ) by norm_num,← zpow_mul]

-- End-to-end identity for the Mahler interpolant at a rational index.
theorem hard_mahler_power
    {L : Type*} [NormedField L] [Algebra ℤ_[7] L]
    [IsBoundedSMul ℤ_[7] L] [IsUltrametricDist L] [CompleteSpace L]
    (lam : L) (hunit : ‖lam^48-1‖ < 1)
    (α : ℤ_[7]) (A : ℤ) (B : ℕ) (hB : 0 < B)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (A:ℚ_[7])/(B:ℚ_[7])) :
    (lam^4 * principalInterp (lam^48) α)^(48*B) = lam^(48*A) :=
  hard_interp_power lam _ (principalInterp_nat _ hunit) α A B
    (hard_rational_index α A B hB h)

end DOAMGalois
#print axioms DOAMGalois.principalInterp_nat
#print axioms DOAMGalois.interp_add
#print axioms DOAMGalois.interp_mul_nat
#print axioms DOAMGalois.interp_int
#print axioms DOAMGalois.hard_rational_index
#print axioms DOAMGalois.hard_interp_power
#print axioms DOAMGalois.hard_mahler_power


namespace DOAMGalois
open Polynomial

-- The finite splitting field can be constructed inside an algebraically
-- closed ambient field, rather than supplied as a separate hypothesis.
theorem hard_no_nonintegral_in_algclosed
    {K L : Type*} [Field K] [Algebra ℚ K] [CharZero K]
    [FiniteDimensional ℚ K] [Field L] [Algebra K L] [IsAlgClosed L]
    (A : ℤ) (B : ℕ) (hB : 0 < B) (hdiv : ¬ (B:ℤ) ∣ A)
    [IsCyclotomicExtension {48*B} ℚ K]
    (i : K) (hi : i^2 = -1) (x : Fin 4 → L)
    (hx : ∀ j, x j ≠ 0)
    (hpow : ∀ j, (x j)^(48*B) =
      algebraMap K L ((hardLambda i j)^(48*A))) :
    algebraMap K L (algebraMap ℚ K ((A:ℚ)/(B:ℚ))) +
      ∑ j, algebraMap K L (hardCoeff i j) * x j ≠ 0 := by
  classical
  let P : K[X] := ∏ j : Fin 4,
    (X^(48*B) - C ((hardLambda i j)^(48*A)))
  have hm : 0 < 48*B := Nat.mul_pos (by decide) hB
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    exact X_pow_sub_C_ne_zero hm _
  have hxroot (j : Fin 4) : x j ∈ P.rootSet L := by
    apply (mem_rootSet_of_ne hP).mpr
    change aeval (x j) (∏ k : Fin 4,
      (X^(48*B) - C ((hardLambda i k)^(48*A)))) = 0
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [hpow j]
  let E := IntermediateField.adjoin K (P.rootSet L)
  letI : P.IsSplittingField K E :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  letI : FiniteDimensional K E := Polynomial.IsSplittingField.finiteDimensional E P
  letI : Normal K E := Normal.of_isSplittingField P
  letI : IsGalois K E := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  let y (j : Fin 4) : E := ⟨x j, IntermediateField.subset_adjoin K _ (hxroot j)⟩
  have hy (j : Fin 4) : y j ≠ 0 := by
    intro h
    apply hx j
    exact congrArg (fun z : E => (z:L)) h
  have hypow (j : Fin 4) : (y j)^(48*B) =
      algebraMap K E ((hardLambda i j)^(48*A)) := by
    apply (algebraMap E L).injective
    rw [map_pow,← IsScalarTower.algebraMap_apply]
    exact hpow j
  intro hz
  apply hard_no_nonintegral_without_embedding A B hB hdiv i hi y hy hypow
  apply (algebraMap E L).injective
  simp only [map_add,map_sum,map_mul,map_zero,← IsScalarTower.algebraMap_apply]
  have hrat : algebraMap E L (algebraMap ℚ E ((A:ℚ)/(B:ℚ))) =
      algebraMap K L (algebraMap ℚ K ((A:ℚ)/(B:ℚ))) := by
    simp only [map_div₀,map_intCast,map_natCast]
  have hyMap (j : Fin 4) : algebraMap E L (y j) = x j := rfl
  rw [hrat]
  simpa only [hyMap] using hz

-- Compatibility of the concrete roots and coefficients with field embeddings.
theorem map_hardLambda {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (i : K) (j : Fin 4) :
    f (hardLambda i j) = hardLambda (f i) j := by
  fin_cases j <;> simp [hardLambda, map_ofNat]

theorem map_hardCoeff {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (i : K) (j : Fin 4) :
    f (hardCoeff i j) = hardCoeff (f i) j := by
  fin_cases j <;> simp [hardCoeff, map_ofNat]

-- Intrinsic version in an algebraically closed characteristic-zero field:
-- the cyclotomic base is generated by roots of unity in that same field.
theorem hard_no_nonintegral_intrinsic
    {L : Type*} [Field L] [CharZero L] [IsAlgClosed L]
    (A : ℤ) (B : ℕ) (hB : 0 < B) (hdiv : ¬ (B:ℤ) ∣ A)
    (i : L) (hi : i^2 = -1) (x : Fin 4 → L)
    (hx : ∀ j, x j ≠ 0)
    (hpow : ∀ j, (x j)^(48*B) = (hardLambda i j)^(48*A)) :
    ((A:L)/(B:L)) + ∑ j, hardCoeff i j * x j ≠ 0 := by
  let m := 48*B
  have hm : 0 < m := Nat.mul_pos (by decide) hB
  letI : NeZero m := ⟨hm.ne'⟩
  let K := IntermediateField.adjoin ℚ
    {z : L | ∃ n ∈ ({m} : Set ℕ), n ≠ 0 ∧ z^n = 1}
  letI : IsCyclotomicExtension {m} ℚ K :=
    IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
      {m} ℚ L (fun n hn hn0 =>
        IsCyclotomicExtension.exists_isPrimitiveRoot L L hn hn0)
  letI : FiniteDimensional ℚ K :=
    IsCyclotomicExtension.finite_of_singleton m ℚ K
  have hi4 : i^4 = 1 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,hi]
    norm_num
  have him : i^m = 1 := by
    change i^(48*B) = 1
    rw [show 48*B = 4*(12*B) by omega,pow_mul,hi4,one_pow]
  let ii : K := ⟨i, IntermediateField.subset_adjoin ℚ _
    ⟨m, Set.mem_singleton m, hm.ne', him⟩⟩
  have hiiMap : algebraMap K L ii = i := rfl
  have hii : ii^2 = -1 := by
    apply (algebraMap K L).injective
    rw [map_pow,map_neg,map_one,hiiMap]
    exact hi
  have hpow' (j : Fin 4) : (x j)^(48*B) =
      algebraMap K L ((hardLambda ii j)^(48*A)) := by
    rw [map_zpow₀,map_hardLambda]
    exact hpow j
  have H := hard_no_nonintegral_in_algclosed A B hB hdiv ii hii x hx hpow'
  intro hz
  apply H
  rw [← IsScalarTower.algebraMap_apply]
  simp only [map_div₀,map_intCast,map_natCast,map_hardCoeff,hiiMap]
  exact hz

end DOAMGalois
#print axioms DOAMGalois.hard_no_nonintegral_in_algclosed
#print axioms DOAMGalois.map_hardLambda
#print axioms DOAMGalois.map_hardCoeff
#print axioms DOAMGalois.hard_no_nonintegral_intrinsic


namespace DOAMGalois
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Exact Gaussian-integer certificate: both coordinates of lambda^48-1
-- are multiples of 7. All computations are ring identities, not native_decide.
theorem hard_principal_unit_certificate
    {L : Type*} [Field L] [CharZero L] (i : L) (hi : i^2 = -1)
    (j : Fin 4) :
    ∃ a b : ℤ, (hardLambda i j)^48 - 1 =
      7 * (a:L) + 7 * (b:L) * i := by
  fin_cases j
  · have h2 : (8+i)^2 = (63:L) + (16:L)*i := by
      linear_combination (1:L) * hi
    have h4 : (8+i)^4 = (3713:L) + (2016:L)*i := by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,h2]
      linear_combination (256:L) * hi
    have h8 : (8+i)^8 = (9722113:L) + (14970816:L)*i := by
      rw [show (8:ℕ) = 4*2 by decide,pow_mul,h4]
      linear_combination (4064256:L) * hi
    have h16 : (8+i)^16 = (-129605850521087:L) + (291095929708416:L)*i := by
      rw [show (16:ℕ) = 8*2 by decide,pow_mul,h8]
      linear_combination (224125331705856:L) * hi
    have h32 : (8+i)^32 = (-67939163803512721389349567487:L) + (-75455471106171625115138736384:L)*i := by
      rw [show (32:ℕ) = 16*2 by decide,pow_mul,h16]
      linear_combination (84736840292807068778781229056:L) * hi
    refine ⟨4395727660240466307977369357292814404758016,(-1428191934544460138564227667969625499677312),?_⟩
    change (8+i)^48 - 1 = 7 * ((4395727660240466307977369357292814404758016:ℤ):L) + 7 * ((-1428191934544460138564227667969625499677312:ℤ):L) * i
    rw [show (48:ℕ) = 16+32 by decide,pow_add,h16,h32]
    push_cast
    linear_combination (-21964780513237549865480720409152703810207744:L) * hi
  · have h2 : (8-i)^2 = (63:L) + (-16:L)*i := by
      linear_combination (1:L) * hi
    have h4 : (8-i)^4 = (3713:L) + (-2016:L)*i := by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,h2]
      linear_combination (256:L) * hi
    have h8 : (8-i)^8 = (9722113:L) + (-14970816:L)*i := by
      rw [show (8:ℕ) = 4*2 by decide,pow_mul,h4]
      linear_combination (4064256:L) * hi
    have h16 : (8-i)^16 = (-129605850521087:L) + (-291095929708416:L)*i := by
      rw [show (16:ℕ) = 8*2 by decide,pow_mul,h8]
      linear_combination (224125331705856:L) * hi
    have h32 : (8-i)^32 = (-67939163803512721389349567487:L) + (75455471106171625115138736384:L)*i := by
      rw [show (32:ℕ) = 16*2 by decide,pow_mul,h16]
      linear_combination (84736840292807068778781229056:L) * hi
    refine ⟨4395727660240466307977369357292814404758016,1428191934544460138564227667969625499677312,?_⟩
    change (8-i)^48 - 1 = 7 * ((4395727660240466307977369357292814404758016:ℤ):L) + 7 * ((1428191934544460138564227667969625499677312:ℤ):L) * i
    rw [show (48:ℕ) = 16+32 by decide,pow_add,h16,h32]
    push_cast
    linear_combination (-21964780513237549865480720409152703810207744:L) * hi
  · have h2 : (-4+7*i)^2 = (-33:L) + (-56:L)*i := by
      linear_combination (49:L) * hi
    have h4 : (-4+7*i)^4 = (-2047:L) + (3696:L)*i := by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,h2]
      linear_combination (3136:L) * hi
    have h8 : (-4+7*i)^8 = (-9470207:L) + (-15131424:L)*i := by
      rw [show (8:ℕ) = 4*2 by decide,pow_mul,h4]
      linear_combination (13660416:L) * hi
    have h16 : (-4+7*i)^16 = (-139275171644927:L) + (286595434969536:L)*i := by
      rw [show (16:ℕ) = 8*2 by decide,pow_mul,h8]
      linear_combination (228959992267776:L) * hi
    have h32 : (-4+7*i)^32 = (-62739369908653660506283219967:L) + (-79831256796069280558507887744:L)*i := by
      rw [show (32:ℕ) = 16*2 by decide,pow_mul,h16]
      linear_combination (82136943345377538337248055296:L) * hi
    refine ⟨4516758611222358415519139688665531701203456,(-980329287968917114698800010404059698407232),?_⟩
    change (-4+7*i)^48 - 1 = 7 * ((4516758611222358415519139688665531701203456:ℤ):L) + 7 * ((-980329287968917114698800010404059698407232:ℤ):L) * i
    rw [show (48:ℕ) = 16+32 by decide,pow_add,h16,h32]
    push_cast
    linear_combination (-22879273765634202344767156475988464347766784:L) * hi
  · have h2 : (-4-7*i)^2 = (-33:L) + (56:L)*i := by
      linear_combination (49:L) * hi
    have h4 : (-4-7*i)^4 = (-2047:L) + (-3696:L)*i := by
      rw [show (4:ℕ) = 2*2 by decide,pow_mul,h2]
      linear_combination (3136:L) * hi
    have h8 : (-4-7*i)^8 = (-9470207:L) + (15131424:L)*i := by
      rw [show (8:ℕ) = 4*2 by decide,pow_mul,h4]
      linear_combination (13660416:L) * hi
    have h16 : (-4-7*i)^16 = (-139275171644927:L) + (-286595434969536:L)*i := by
      rw [show (16:ℕ) = 8*2 by decide,pow_mul,h8]
      linear_combination (228959992267776:L) * hi
    have h32 : (-4-7*i)^32 = (-62739369908653660506283219967:L) + (79831256796069280558507887744:L)*i := by
      rw [show (32:ℕ) = 16*2 by decide,pow_mul,h16]
      linear_combination (82136943345377538337248055296:L) * hi
    refine ⟨4516758611222358415519139688665531701203456,980329287968917114698800010404059698407232,?_⟩
    change (-4-7*i)^48 - 1 = 7 * ((4516758611222358415519139688665531701203456:ℤ):L) + 7 * ((980329287968917114698800010404059698407232:ℤ):L) * i
    rw [show (48:ℕ) = 16+32 by decide,pow_add,h16,h32]
    push_cast
    linear_combination (-22879273765634202344767156475988464347766784:L) * hi

-- The exact Gaussian certificate implies the principal-unit norm bound.
theorem hard_principal_unit_norm
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [IsUltrametricDist L] (i : L) (hi : i^2 = -1) (j : Fin 4) :
    ‖(hardLambda i j)^48 - 1‖ < 1 := by
  have hnInt (z : ℤ) : ‖(z:L)‖ ≤ 1 := by
    rw [← map_intCast (algebraMap ℚ_[7] L),norm_algebraMap']
    exact Padic.norm_int_le_one z
  have hn7 : ‖(7:L)‖ < 1 := by
    have H := norm_algebraMap' L (7:ℚ_[7])
    rw [map_ofNat] at H
    rw [H]
    exact Padic.norm_p_lt_one
  have hni : ‖i‖ ≤ 1 := by
    have H := congrArg (fun z : L => ‖z‖) hi
    rw [norm_pow,norm_neg,norm_one] at H
    nlinarith [norm_nonneg i]
  obtain ⟨a,b,hab⟩ := hard_principal_unit_certificate i hi j
  rw [hab]
  apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
  apply max_lt
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hnInt a)).trans_lt hn7
  · rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hni).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) (hnInt b)).trans_lt hn7)

-- The actual Mahler zero function for the four concrete roots.
noncomputable def hardMahlerF
    {L : Type*} [NormedField L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    (i : L) (α : ℤ_[7]) : L :=
  algebraMap ℚ_[7] L (4 + 48*(α:ℚ_[7])) +
    ∑ j : Fin 4, hardCoeff i j *
      ((hardLambda i j)^4 * principalInterp ((hardLambda i j)^48) α)

-- No nonintegral rational index can be a zero of this concrete interpolant.
-- The denominator obstruction and principal-unit conditions are both proved.
theorem hard_mahler_no_nonintegral_zero
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7])
    (A : ℤ) (B : ℕ) (hB : 0 < B) (hdiv : ¬ (B:ℤ) ∣ A)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (A:ℚ_[7])/(B:ℚ_[7])) :
    hardMahlerF i α ≠ 0 := by
  let x (j : Fin 4) : L :=
    (hardLambda i j)^4 * principalInterp ((hardLambda i j)^48) α
  have hu (j : Fin 4) : ‖(hardLambda i j)^48 - 1‖ < 1 :=
    hard_principal_unit_norm i hi j
  have hpow (j : Fin 4) : (x j)^(48*B) = (hardLambda i j)^(48*A) :=
    hard_mahler_power _ (hu j) α A B hB h
  have hlam (j : Fin 4) : hardLambda i j ≠ 0 := by
    intro hz
    have H := hu j
    rw [hz] at H
    norm_num at H
  have hx (j : Fin 4) : x j ≠ 0 := by
    intro hz
    have H := hpow j
    rw [hz,zero_pow (Nat.mul_pos (by decide) hB).ne'] at H
    exact (zpow_ne_zero _ (hlam j)) H.symm
  have H := hard_no_nonintegral_intrinsic A B hB hdiv i hi x hx hpow
  intro hz
  apply H
  unfold hardMahlerF at hz
  rw [h,map_div₀,map_intCast,map_natCast] at hz
  exact hz

-- The continuous interpolation agrees with the original exponential
-- formula at each natural index 4+48n.
theorem hard_mahler_nat
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (n : ℕ) :
    hardMahlerF i (n:ℤ_[7]) =
      ((4+48*n:ℕ):L) + ∑ j : Fin 4, hardCoeff i j * (hardLambda i j)^(4+48*n) := by
  unfold hardMahlerF
  have hterm (j : Fin 4) :
      principalInterp ((hardLambda i j)^48) (n:ℤ_[7]) =
        ((hardLambda i j)^48)^n :=
    principalInterp_nat _ (hard_principal_unit_norm i hi j) n
  simp only [PadicInt.coe_natCast,map_add,map_mul,map_ofNat,map_natCast,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hterm,pow_add,pow_mul]

end DOAMGalois
#print axioms DOAMGalois.hard_principal_unit_certificate
#print axioms DOAMGalois.hard_principal_unit_norm
#print axioms DOAMGalois.hard_mahler_no_nonintegral_zero
#print axioms DOAMGalois.hard_mahler_nat


namespace DOAMGalois
open Polynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- The integer case differs from ordinary integer exponentiation by
-- a 48th root of unity for each exponential term.
theorem hard_integer_twist
    {L : Type*} [Field L] (lam x : L) (hlam : lam ≠ 0)
    (n : ℤ) (hp : x^48 = lam^(48*n)) :
    ∃ t : L, t^48 = 1 ∧ x = lam^n * t := by
  have hln : lam^n ≠ 0 := zpow_ne_zero _ hlam
  have hpow : (lam^n)^48 = lam^(48*n) := by
    rw [← zpow_natCast,← zpow_mul]
    congr 1
    ring
  refine ⟨x / lam^n, ?_, ?_⟩
  · rw [div_pow,hp,hpow,div_self (zpow_ne_zero _ hlam)]
  · field_simp

-- The actual p-adic values satisfy this twist decomposition at
-- every integral index, including negative indices.
theorem hard_mahler_integer_twists
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (n : ℤ)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (n:ℚ_[7])) :
    ∀ j : Fin 4, ∃ t : L, t^48 = 1 ∧
      (hardLambda i j)^4 * principalInterp ((hardLambda i j)^48) α =
        (hardLambda i j)^n * t := by
  intro j
  have hu := hard_principal_unit_norm i hi j
  have hlam : hardLambda i j ≠ 0 := by
    intro hz
    rw [hz] at hu
    norm_num at hu
  have hp := hard_mahler_power (hardLambda i j) hu α n 1 (by decide)
    (by simpa using h)
  exact hard_integer_twist _ _ hlam n (by simpa using hp)

-- Either square root of -1 in the complex field has the same
-- Gaussian norms; the proof uses exact squares rather than square roots.
theorem hard_complex_norms (i : ℂ) (hi : i^2 = -1) :
    (∀ j : Fin 4, ‖hardLambda i j‖^2 = 65) ∧
    ‖hardCoeff i 0‖ ≤ 34 ∧ ‖hardCoeff i 1‖ ≤ 34 ∧
    ‖hardCoeff i 2‖ ≤ 5 ∧ ‖hardCoeff i 3‖ ≤ 5 := by
  have H : (i-Complex.I)*(i+Complex.I) = 0 := by
    calc
      _ = i^2-Complex.I^2 := by ring
      _ = 0 := by rw [hi,Complex.I_sq,sub_self]
  have hi' : i = Complex.I ∨ i = -Complex.I := by
    rcases mul_eq_zero.mp H with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have hc2 : ‖hardCoeff i 2‖^2 = 17 := by
    rcases hi' with h|h <;> rw [h,Complex.sq_norm] <;>
      norm_num [hardCoeff,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  have hc3 : ‖hardCoeff i 3‖^2 = 17 := by
    rcases hi' with h|h <;> rw [h,Complex.sq_norm] <;>
      norm_num [hardCoeff,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro j
    fin_cases j <;> rcases hi' with h|h <;> rw [h,Complex.sq_norm] <;>
      norm_num [hardLambda,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  · norm_num [hardCoeff]
  · norm_num [hardCoeff]
  · nlinarith [norm_nonneg (hardCoeff i 2)]
  · nlinarith [norm_nonneg (hardCoeff i 3)]

-- Any integer relation with these power identities is impossible
-- for n <= -2: the total exponential contribution has norm <= 78/65.
theorem hard_negative_complex_relation
    (n : ℤ) (hn : n ≤ -2) (i : ℂ) (hi : i^2 = -1)
    (x : Fin 4 → ℂ)
    (hpow : ∀ j, (x j)^48 = (hardLambda i j)^(48*n)) :
    (n:ℂ) + ∑ j, hardCoeff i j * x j ≠ 0 := by
  obtain ⟨hl,hc0,hc1,hc2,hc3⟩ := hard_complex_norms i hi
  have hnorm (j : Fin 4) : ‖x j‖ = ‖hardLambda i j‖^n := by
    apply (pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _)
      (by decide : (48:ℕ) ≠ 0)).mp
    have H := congrArg (fun z : ℂ => ‖z‖) (hpow j)
    rw [norm_pow,norm_zpow] at H
    calc
      ‖x j‖^48 = ‖hardLambda i j‖^(48*n) := H
      _ = (‖hardLambda i j‖^n)^48 := by
        rw [← zpow_natCast,← zpow_mul]
        congr 1
        ring
  have hx (j : Fin 4) : ‖x j‖ ≤ (1/65:ℝ) := by
    have hge : 1 ≤ ‖hardLambda i j‖ := by
      nlinarith [hl j,norm_nonneg (hardLambda i j)]
    rw [hnorm j]
    calc
      _ ≤ ‖hardLambda i j‖^(-2:ℤ) := zpow_le_zpow_right₀ hge hn
      _ = (1/65:ℝ) := by
        rw [show (-2:ℤ) = -(2:ℤ) by decide,zpow_neg]
        rw [show ‖hardLambda i j‖^(2:ℤ) = ‖hardLambda i j‖^(2:ℕ) by norm_num,hl j]
        norm_num
  have ht0 : ‖hardCoeff i 0 * x 0‖ ≤ (34/65:ℝ) := by
    rw [norm_mul]
    exact (mul_le_mul hc0 (hx 0) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht1 : ‖hardCoeff i 1 * x 1‖ ≤ (34/65:ℝ) := by
    rw [norm_mul]
    exact (mul_le_mul hc1 (hx 1) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht2 : ‖hardCoeff i 2 * x 2‖ ≤ (5/65:ℝ) := by
    rw [norm_mul]
    exact (mul_le_mul hc2 (hx 2) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht3 : ‖hardCoeff i 3 * x 3‖ ≤ (5/65:ℝ) := by
    rw [norm_mul]
    exact (mul_le_mul hc3 (hx 3) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  have hs : ‖∑ j, hardCoeff i j * x j‖ ≤ (78/65:ℝ) := by
    apply le_trans (norm_sum_le _ _)
    rw [Fin.sum_univ_four]
    linarith
  have hnR : (n:ℝ) ≤ -2 := by exact_mod_cast hn
  intro hz
  have he : (∑ j, hardCoeff i j * x j) = -(n:ℂ) :=
    eq_neg_of_add_eq_zero_right hz
  rw [he,norm_neg,Complex.norm_intCast,abs_of_nonpos (by linarith : (n:ℝ) ≤ 0)] at hs
  linarith

-- Transport an algebraic integer-index relation to the complex field
-- through the relative algebraic closure of Q inside the ambient field.
-- This does not posit an embedding of the whole p-adic field into C.
theorem hard_negative_relation
    {L : Type*} [Field L] [CharZero L]
    (n : ℤ) (hn : n ≤ -2) (i : L) (hi : i^2 = -1)
    (x : Fin 4 → L)
    (hpow : ∀ j, (x j)^48 = (hardLambda i j)^(48*n)) :
    (n:L) + ∑ j, hardCoeff i j * x j ≠ 0 := by
  let K := algebraicClosure ℚ L
  have hiInt : IsIntegral ℚ i := by
    refine ⟨X^2-C (-1),monic_X_pow_sub_C _ (by decide),?_⟩
    simp [hi]
  let ii : K := ⟨i,hiInt⟩
  have hiMap : algebraMap K L ii = i := rfl
  have hii : ii^2 = -1 := by
    apply (algebraMap K L).injective
    rw [map_pow,map_neg,map_one,hiMap]
    exact hi
  have hxInt (j : Fin 4) : IsIntegral K (x j) := by
    refine ⟨X^48-C ((hardLambda ii j)^(48*n)),
      monic_X_pow_sub_C _ (by decide),?_⟩
    change (X^48-C ((hardLambda ii j)^(48*n))).eval₂ (algebraMap K L) (x j) = 0
    rw [eval₂_sub,eval₂_X_pow,eval₂_C,map_zpow₀,map_hardLambda,hiMap,hpow j,sub_self]
  have hxQ (j : Fin 4) : IsIntegral ℚ (x j) :=
    isIntegral_trans (x j) (hxInt j)
  let y (j : Fin 4) : K := ⟨x j,hxQ j⟩
  have hyMap (j : Fin 4) : algebraMap K L (y j) = x j := rfl
  have hypow (j : Fin 4) : (y j)^48 = (hardLambda ii j)^(48*n) := by
    apply (algebraMap K L).injective
    rw [map_pow,map_zpow₀,map_hardLambda,hiMap,hyMap]
    exact hpow j
  intro hz
  have hyz : (n:K) + ∑ j, hardCoeff ii j * y j = 0 := by
    apply (algebraMap K L).injective
    simpa only [map_add,map_intCast,map_sum,map_mul,map_hardCoeff,hiMap,hyMap,map_zero] using hz
  let f : K →+* ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom
  have hfi : (f ii)^2 = -1 := by
    rw [← map_pow,hii,map_neg,map_one]
  have hfPow (j : Fin 4) : (f (y j))^48 = (hardLambda (f ii) j)^(48*n) := by
    have H := congrArg (fun z : K => f z) (hypow j)
    simpa only [map_pow,map_zpow₀,map_hardLambda] using H
  apply hard_negative_complex_relation n hn (f ii) hfi (fun j => f (y j)) hfPow
  have H := congrArg (fun z : K => f z) hyz
  simpa only [map_add,map_intCast,map_sum,map_mul,map_hardCoeff,map_zero] using H

-- The negative-index obstruction for the actual Mahler zero function.
theorem hard_mahler_no_negative_two
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (n : ℤ)
    (hn : n ≤ -2)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (n:ℚ_[7])) :
    hardMahlerF i α ≠ 0 := by
  let x (j : Fin 4) : L :=
    (hardLambda i j)^4 * principalInterp ((hardLambda i j)^48) α
  have hpow (j : Fin 4) : (x j)^48 = (hardLambda i j)^(48*n) := by
    have H := hard_mahler_power (hardLambda i j)
      (hard_principal_unit_norm i hi j) α n 1 (by decide) (by simpa using h)
    simpa using H
  intro hz
  apply hard_negative_relation n hn i hi x hpow
  unfold hardMahlerF at hz
  rw [h,map_intCast] at hz
  exact hz

end DOAMGalois
#print axioms DOAMGalois.hard_integer_twist
#print axioms DOAMGalois.hard_mahler_integer_twists
#print axioms DOAMGalois.hard_complex_norms
#print axioms DOAMGalois.hard_negative_complex_relation
#print axioms DOAMGalois.hard_negative_relation
#print axioms DOAMGalois.hard_mahler_no_negative_two


namespace DOAMGalois
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- A closed ultrametric unit ball is stable under powers.
theorem principal_power_near_one
    {L : Type*} [NormedField L] [IsUltrametricDist L]
    (q : L) (hq : ‖q-1‖ < 1) (n : ℕ) :
    ‖q^n-1‖ ≤ ‖q-1‖ := by
  have hq1 : ‖q‖ ≤ 1 := by
    calc
      ‖q‖ = ‖(q-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ max ‖q-1‖ ‖(1:L)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := by rw [norm_one]; exact max_le hq.le le_rfl
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,show q^n*q-1 = (q^n-1)*q+(q-1) by ring]
    apply le_trans (IsUltrametricDist.norm_add_le_max _ _)
    apply max_le _ le_rfl
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hq1).trans ih

-- Extend the closed-ball estimate by density of natural numbers in Z_7.
theorem interp_near_one
    {L : Type*} [NormedField L] [IsUltrametricDist L]
    (q : L) (hq : ‖q-1‖ < 1) (f : C(ℤ_[7], L))
    (hf : ∀ n : ℕ, f (n : ℤ_[7]) = q^n) (α : ℤ_[7]) :
    ‖f α-1‖ ≤ ‖q-1‖ := by
  refine PadicInt.denseRange_natCast.induction_on α ?_ ?_
  · exact isClosed_le (f.continuous.sub continuous_const).norm continuous_const
  · intro n
    rw [hf]
    exact principal_power_near_one q hq n

theorem ultra_sum_lt_one
    {L ι : Type*} [NormedField L] [IsUltrametricDist L]
    (s : Finset ι) (f : ι → L)
    (h : ∀ j ∈ s, ‖f j‖ < 1) :
    ‖∑ j ∈ s, f j‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

-- Roots of unity of order dividing 48 cannot be nontrivially
-- congruent to 1 in residue characteristic 7.
theorem root48_near_one_eq_one
    {L : Type*} [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[7] L] [IsUltrametricDist L]
    (t : L) (ht : t^48 = 1) (hnear : ‖t-1‖ < 1) : t = 1 := by
  let S : L := ∑ k ∈ Finset.range 48, t^k
  have hsum : ‖S-(48:L)‖ < 1 := by
    have H := ultra_sum_lt_one (Finset.range 48) (fun k : ℕ => t^k-1)
      (fun k _ => (principal_power_near_one t hnear k).trans_lt hnear)
    simpa [S,Finset.sum_sub_distrib] using H
  have h48 : ‖(48:L)‖ = 1 := by
    rw [← map_ofNat (algebraMap ℚ_[7] L),norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (by decide)
  have hS : S ≠ 0 := by
    intro hz
    rw [hz,zero_sub,norm_neg,h48] at hsum
    exact (lt_irrefl _ hsum)
  have hp := geom_sum_mul t 48
  change S*(t-1) = t^48-1 at hp
  rw [ht,sub_self] at hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_left hS)

-- The exact constant part of the exponential sum at ordinary index 4.
theorem hard_exp_sum_four {L : Type*} [Field L] [CharZero L]
    (i : L) (hi : i^2 = -1) :
    ∑ j : Fin 4, hardCoeff i j * (hardLambda i j)^4 = (228716:L) := by
  have a2 : (8+i)^2 = 63+16*i := by linear_combination hi
  have ac2 : (8-i)^2 = 63-16*i := by linear_combination hi
  have b2 : (-4+7*i)^2 = -33-56*i := by linear_combination 49*hi
  have bc2 : (-4-7*i)^2 = -33+56*i := by linear_combination 49*hi
  have a4 : (8+i)^4 = 3713+2016*i := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,a2]
    linear_combination 256*hi
  have ac4 : (8-i)^4 = 3713-2016*i := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,ac2]
    linear_combination 256*hi
  have b4 : (-4+7*i)^4 = -2047+3696*i := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,b2]
    linear_combination 3136*hi
  have bc4 : (-4-7*i)^4 = -2047-3696*i := by
    rw [show (4:ℕ)=2*2 by decide,pow_mul,bc2]
    linear_combination 3136*hi
  rw [Fin.sum_univ_four]
  -- Use concrete Fin indices rather than an expanded exponent.
  change 34*(8+i)^4+34*(8-i)^4+(4+i)*(-4+7*i)^4+
    (4-i)*(-4-7*i)^4 = _
  rw [a4,ac4,b4,bc4]
  linear_combination 7392*hi

-- The Gaussian coefficients and roots belong to the ultrametric unit ball.
theorem hard_padic_coeff_norms
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [IsUltrametricDist L] (i : L) (hi : i^2 = -1) :
    (∀ j : Fin 4, ‖hardCoeff i j‖ ≤ 1) ∧
    (∀ j : Fin 4, ‖hardLambda i j‖ ≤ 1) := by
  have hnInt (z : ℤ) : ‖(z:L)‖ ≤ 1 := by
    rw [← map_intCast (algebraMap ℚ_[7] L),norm_algebraMap']
    exact Padic.norm_int_le_one z
  have hni : ‖i‖ ≤ 1 := by
    have H := congrArg (fun z : L => ‖z‖) hi
    rw [norm_pow,norm_neg,norm_one] at H
    nlinarith [norm_nonneg i]
  have hlinear (a b : ℤ) : ‖(a:L)+(b:L)*i‖ ≤ 1 := by
    apply le_trans (IsUltrametricDist.norm_add_le_max _ _)
    apply max_le (hnInt a)
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hni).trans (hnInt b)
  constructor
  · intro j
    fin_cases j
    · simpa [hardCoeff] using hnInt 34
    · simpa [hardCoeff] using hnInt 34
    · simpa [hardCoeff] using hlinear 4 1
    · simpa [hardCoeff,sub_eq_add_neg] using hlinear 4 (-1)
  · intro j
    fin_cases j
    · simpa [hardLambda] using hlinear 8 1
    · simpa [hardLambda,sub_eq_add_neg] using hlinear 8 (-1)
    · simpa [hardLambda] using hlinear (-4) 7
    · simpa [hardLambda,sub_eq_add_neg] using hlinear (-4) (-7)

-- Every integral zero has index n = 2 mod 7.
theorem hard_mahler_integer_residue
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (n : ℤ)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (n:ℚ_[7]))
    (hz : hardMahlerF i α = 0) : n % 7 = 2 := by
  obtain ⟨hc,hl⟩ := hard_padic_coeff_norms i hi
  let f (j : Fin 4) := principalInterp ((hardLambda i j)^48) α
  have hf (j : Fin 4) : ‖f j-1‖ < 1 :=
    (interp_near_one _ (hard_principal_unit_norm i hi j) _
      (principalInterp_nat _ (hard_principal_unit_norm i hi j)) α).trans_lt
        (hard_principal_unit_norm i hi j)
  have ht (j : Fin 4) :
      ‖hardCoeff i j * ((hardLambda i j)^4*(f j-1))‖ < 1 := by
    rw [norm_mul,norm_mul,norm_pow]
    have hpow : ‖hardLambda i j‖^4 ≤ 1 := by
      exact pow_le_one₀ (norm_nonneg _) (hl j)
    calc
      _ ≤ 1*(1*‖f j-1‖) := mul_le_mul (hc j)
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) (by norm_num)
      _ < 1 := by simpa using hf j
  have hs := ultra_sum_lt_one Finset.univ
    (fun j : Fin 4 => hardCoeff i j * ((hardLambda i j)^4*(f j-1)))
    (fun j _ => ht j)
  have hsum : (∑ j : Fin 4, hardCoeff i j * ((hardLambda i j)^4*(f j-1))) =
      -(n:L)-(228716:L) := by
    unfold hardMahlerF at hz
    rw [h,map_intCast] at hz
    have H : (∑ j : Fin 4, hardCoeff i j * ((hardLambda i j)^4*(f j-1))) =
        (∑ j : Fin 4, hardCoeff i j * ((hardLambda i j)^4*f j)) -
        ∑ j : Fin 4, hardCoeff i j * (hardLambda i j)^4 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [H,hard_exp_sum_four i hi]
    have hz' : (n:L) + ∑ j : Fin 4, hardCoeff i j * ((hardLambda i j)^4*f j) = 0 := hz
    linear_combination hz'
  rw [hsum,show -(n:L)-(228716:L) = -((n+228716:ℤ):L) by push_cast; ring,
    norm_neg,← map_intCast (algebraMap ℚ_[7] L),norm_algebraMap'] at hs
  have hd : (7:ℤ) ∣ n+228716 := Padic.norm_intCast_lt_one_iff.mp hs
  omega

theorem hard_mahler_positive_integer_zero
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (n : ℤ)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (n:ℚ_[7]))
    (hz : hardMahlerF i α = 0) : 0 < n := by
  have hr := hard_mahler_integer_residue i hi α n h hz
  by_contra hn
  have hn0 : n ≤ 0 := by omega
  by_cases hsmall : n ≤ -2
  · exact hard_mahler_no_negative_two i hi α n hsmall h hz
  · omega

end DOAMGalois
#print axioms DOAMGalois.principal_power_near_one
#print axioms DOAMGalois.interp_near_one
#print axioms DOAMGalois.ultra_sum_lt_one
#print axioms DOAMGalois.root48_near_one_eq_one
#print axioms DOAMGalois.hard_exp_sum_four
#print axioms DOAMGalois.hard_padic_coeff_norms
#print axioms DOAMGalois.hard_mahler_integer_residue
#print axioms DOAMGalois.hard_mahler_positive_integer_zero


namespace DOAMGalois
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- The exponent table is exact: g=1+2i generates the residue group.
def hardTwistExponent : Fin 4 → ℕ := ![34,46,40,40]

-- Each table entry is certified by an exact Gaussian integer identity.
theorem hard_generator_certificate
    {L : Type*} [Field L] [CharZero L] (i : L) (hi : i^2 = -1) :
    (∃ a b : ℤ, (1+2*i)^48-1 = 7*(a:L)+7*(b:L)*i) ∧
    (∀ j : Fin 4, ∃ a b : ℤ,
      (1+2*i)^(hardTwistExponent j)-hardLambda i j = 7*(a:L)+7*(b:L)*i) ∧
    (∃ a b : ℤ, (1+2*i)^12-(-i) = 7*(a:L)+7*(b:L)*i) ∧
    (∃ a b : ℤ, (1+2*i)^16-4 = 7*(a:L)+7*(b:L)*i) ∧
    (∃ a b : ℤ, (1+2*i)^24-(-1) = 7*(a:L)+7*(b:L)*i) := by
  have h2 : (1+2*i)^2 = (-3:L)+(4:L)*i := by
    linear_combination 4*hi
  have h4 : (1+2*i)^4 = (-7:L)+(-24:L)*i := by
    rw [show (4:ℕ) = 2+2 by decide,pow_add,h2]
    linear_combination (16:L)*hi
  have h8 : (1+2*i)^8 = (-527:L)+(336:L)*i := by
    rw [show (8:ℕ) = 4+4 by decide,pow_add,h4]
    linear_combination (576:L)*hi
  have h12 : (1+2*i)^12 = (11753:L)+(10296:L)*i := by
    rw [show (12:ℕ) = 4+8 by decide,pow_add,h4,h8]
    linear_combination (-8064:L)*hi
  have h16 : (1+2*i)^16 = (164833:L)+(-354144:L)*i := by
    rw [show (16:ℕ) = 8+8 by decide,pow_add,h8]
    linear_combination (112896:L)*hi
  have h24 : (1+2*i)^24 = (32125393:L)+(242017776:L)*i := by
    rw [show (24:ℕ) = 12+12 by decide,pow_add,h12]
    linear_combination (106007616:L)*hi
  have h32 : (1+2*i)^32 = (-98248054847:L)+(-116749235904:L)*i := by
    rw [show (32:ℕ) = 16+16 by decide,pow_add,h16]
    linear_combination (125417972736:L)*hi
  have h34 : (1+2*i)^34 = (761741108157:L)+(-42744511676:L)*i := by
    rw [show (34:ℕ) = 32+2 by decide,pow_add,h32,h2]
    linear_combination (-466996943616:L)*hi
  have h40 : (1+2*i)^40 = (91004468168113:L)+(28515500892816:L)*i := by
    rw [show (40:ℕ) = 32+8 by decide,pow_add,h32,h8]
    linear_combination (-39227743263744:L)*hi
  have h46 : (1+2*i)^46 = (9392840736385317:L)+(7340510203856444:L)*i := by
    rw [show (46:ℕ) = 34+12 by decide,pow_add,h34,h12]
    linear_combination (-440097492216096:L)*hi
  have h48 : (1+2*i)^48 = (-57540563024581727:L)+(15549832333971936:L)*i := by
    rw [show (48:ℕ) = 24+24 by decide,pow_add,h24]
    linear_combination (58572603899986176:L)*hi

  refine ⟨?_,?_,?_,?_,?_⟩
  · refine ⟨(-8220080432083104),(2221404619138848),?_⟩
    change (1+2*i)^48-1 = _
    rw [h48]
    push_cast
    ring
  · intro j
    fin_cases j
    · refine ⟨(108820158307),(-6106358811),?_⟩
      change (1+2*i)^34-(8+i) = _
      rw [h34]
      push_cast
      ring
    · refine ⟨(1341834390912187),(1048644314836635),?_⟩
      change (1+2*i)^46-(8-i) = _
      rw [h46]
      push_cast
      ring
    · refine ⟨(13000638309731),(4073642984687),?_⟩
      change (1+2*i)^40-(-4+7*i) = _
      rw [h40]
      push_cast
      ring
    · refine ⟨(13000638309731),(4073642984689),?_⟩
      change (1+2*i)^40-(-4-7*i) = _
      rw [h40]
      push_cast
      ring
  · refine ⟨(1679),(1471),?_⟩
    change (1+2*i)^12-(-i) = _
    rw [h12]
    push_cast
    ring
  · refine ⟨(23547),(-50592),?_⟩
    change (1+2*i)^16-4 = _
    rw [h16]
    push_cast
    ring
  · refine ⟨(4589342),(34573968),?_⟩
    change (1+2*i)^24-(-1) = _
    rw [h24]
    push_cast
    ring

theorem gaussian_seven_small
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [IsUltrametricDist L] (i : L) (hi : i^2 = -1) (a b : ℤ) :
    ‖7*(a:L)+7*(b:L)*i‖ < 1 := by
  have hnInt (z : ℤ) : ‖(z:L)‖ ≤ 1 := by
    rw [← map_intCast (algebraMap ℚ_[7] L),norm_algebraMap']
    exact Padic.norm_int_le_one z
  have hn7 : ‖(7:L)‖ < 1 := by
    have H := norm_algebraMap' L (7:ℚ_[7])
    rw [map_ofNat] at H
    rw [H]
    exact Padic.norm_p_lt_one
  have hni : ‖i‖ ≤ 1 := by
    have H := congrArg (fun z : L => ‖z‖) hi
    rw [norm_pow,norm_neg,norm_one] at H
    nlinarith [norm_nonneg i]
  apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
  apply max_lt
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hnInt a)).trans_lt hn7
  · rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hni).trans_lt
      ((mul_le_of_le_one_right (norm_nonneg _) (hnInt b)).trans_lt hn7)

theorem near_one_norm
    {L : Type*} [NormedField L] [IsUltrametricDist L]
    (u : L) (hu : ‖u-1‖ < 1) : ‖u‖ = 1 := by
  have hle : ‖u‖ ≤ 1 := by
    calc
      ‖u‖ = ‖(u-1)+1‖ := by rw [sub_add_cancel]
      _ ≤ max ‖u-1‖ ‖(1:L)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := by rw [norm_one]; exact max_le hu.le le_rfl
  apply le_antisymm hle
  by_contra hn
  have H := IsUltrametricDist.norm_add_le_max u (-(u-1))
  rw [show u + -(u-1) = 1 by ring,norm_one,norm_neg] at H
  exact (not_le_of_gt (max_lt (lt_of_not_ge hn) hu)) H

theorem near_one_mul
    {L : Type*} [NormedField L] [IsUltrametricDist L]
    (u v : L) (hu : ‖u-1‖ < 1) (hv : ‖v-1‖ < 1) :
    ‖u*v-1‖ < 1 := by
  rw [show u*v-1 = (u-1)*v+(v-1) by ring]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
  rw [norm_mul,near_one_norm v hv,mul_one]
  exact max_lt hu hv

theorem near_one_div
    {L : Type*} [NormedField L] [IsUltrametricDist L]
    (u v : L) (hu : ‖u-1‖ < 1) (hv : ‖v-1‖ < 1) :
    ‖u/v-1‖ < 1 := by
  have hvn : v ≠ 0 := by
    intro hz
    rw [hz,zero_sub,norm_neg,norm_one] at hv
    exact (lt_irrefl _ hv)
  rw [show u/v-1 = (u-v)/v by field_simp,
    norm_div,near_one_norm v hv,div_one,
    show u-v = (u-1)+(-(v-1)) by ring]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (by rw [norm_neg]; exact max_lt hu hv)

theorem root48_norm
    {L : Type*} [NormedField L] (t : L) (ht : t^48 = 1) : ‖t‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    (by decide : (48:ℕ) ≠ 0)).mp
  rw [one_pow,← norm_pow,ht,norm_one]

theorem principal48_unique
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [IsUltrametricDist L] (u v : L) (hu : ‖u-1‖ < 1)
    (hv : ‖v-1‖ < 1) (hpow : u^48 = v^48) : u = v := by
  have hvn : v ≠ 0 := by
    intro hz
    rw [hz,zero_sub,norm_neg,norm_one] at hv
    exact lt_irrefl _ hv
  have hr : (u/v)^48 = 1 := by
    rw [div_pow,hpow,div_self (pow_ne_zero _ hvn)]
  exact (div_eq_one_iff_eq hvn).mp
    (root48_near_one_eq_one (u/v) hr (near_one_div u v hu hv))

-- Construct the 48th root lift using Mahler interpolation at 1/48 in Z_7.
-- No Hensel existence hypothesis is needed.
theorem exists_generator_lift
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) :
    ∃ η : L, η^48 = 1 ∧ ‖(1+2*i)-η‖ < 1 ∧
      (∀ j : Fin 4, ‖hardLambda i j-η^(hardTwistExponent j)‖ < 1) ∧
      η^12 = -i := by
  obtain ⟨h48,hj,h12,h16,h24⟩ := hard_generator_certificate i hi
  let g : L := 1+2*i
  have hq : ‖g^48-1‖ < 1 := by
    obtain ⟨a,b,h⟩ := h48
    change g^48-1 = _ at h
    rw [h]
    exact gaussian_seven_small i hi a b
  let δ : ℤ_[7] := (48:ℤ_[7]).inv
  have hδ : (48:ℤ_[7])*δ = 1 := by
    apply PadicInt.mul_inv
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  let f := principalInterp (g^48)
  let v : L := f δ
  have hv : ‖v-1‖ < 1 :=
    (interp_near_one _ hq f (principalInterp_nat _ hq) δ).trans_lt hq
  have hvn : v ≠ 0 := by
    intro hz
    rw [hz,zero_sub,norm_neg,norm_one] at hv
    exact lt_irrefl _ hv
  have hv48 : v^48 = g^48 := by
    have H := interp_mul_nat (g^48) f (principalInterp_nat _ hq) 48 δ
    change f ((48:ℤ_[7])*δ) = v^48 at H
    rw [hδ] at H
    have H1 := principalInterp_nat (g^48) hq 1
    change f 1 = (g^48)^1 at H1
    rw [pow_one] at H1
    exact H.symm.trans H1
  let η := g/v
  have hη : η^48 = 1 := by
    change (g/v)^48 = 1
    rw [div_pow,← hv48,div_self (pow_ne_zero _ hvn)]
  have hηnorm : ‖η‖ = 1 := root48_norm η hη
  have hg : g = η*v := by dsimp [η]; field_simp
  have hnear (k : ℕ) : ‖g^k-η^k‖ < 1 := by
    rw [hg,mul_pow,show (η^k)*(v^k)-η^k = η^k*(v^k-1) by ring,
      norm_mul,norm_pow,hηnorm,one_pow,one_mul]
    exact (principal_power_near_one v hv k).trans_lt hv
  have hclose (k : ℕ) (w : L)
      (hw : ∃ a b : ℤ, g^k-w = 7*(a:L)+7*(b:L)*i) :
      ‖w-η^k‖ < 1 := by
    obtain ⟨a,b,hab⟩ := hw
    rw [show w-η^k = -(g^k-w)+(g^k-η^k) by ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [norm_neg,hab]
    exact max_lt (gaussian_seven_small i hi a b) (hnear k)
  have hI : (-i)^48 = 1 := by
    have h4 : (-i)^4 = 1 := by
      rw [show (4:ℕ)=2*2 by decide,pow_mul,neg_sq,hi]
      norm_num
    rw [show (48:ℕ)=4*12 by decide,pow_mul,h4,one_pow]
  have hη12 : (η^12)^48 = 1 := by rw [← pow_mul,show 12*48=48*12 by decide,pow_mul,hη,one_pow]
  have hη12n : ‖η^12‖ = 1 := root48_norm _ hη12
  have hIn : ‖(-i)/η^12-1‖ < 1 := by
    have h := hclose 12 (-i) h12
    have hn : η^12 ≠ 0 := by
      intro hz
      rw [hz,norm_zero] at hη12n
      exact zero_ne_one hη12n
    rw [show (-i)/η^12-1 = (-i-η^12)/η^12 by rw [sub_div,div_self hn],
      norm_div,hη12n,div_one]
    exact h
  have hratio : ((-i)/η^12)^48 = 1 := by rw [div_pow,hI,hη12,div_one]
  have heq := root48_near_one_eq_one _ hratio hIn
  have hlast : η^12 = -i := by
    have hn : η^12 ≠ 0 := by
      intro hz
      rw [hz,norm_zero] at hη12n
      exact zero_ne_one hη12n
    exact ((div_eq_one_iff_eq hn).mp heq).symm
  refine ⟨η,hη,?_,?_,hlast⟩
  · simpa only [pow_one] using hnear 1
  · intro j
    exact hclose _ _ (hj j)

end DOAMGalois
#print axioms DOAMGalois.hard_generator_certificate
#print axioms DOAMGalois.gaussian_seven_small
#print axioms DOAMGalois.near_one_norm
#print axioms DOAMGalois.near_one_mul
#print axioms DOAMGalois.near_one_div
#print axioms DOAMGalois.root48_norm
#print axioms DOAMGalois.principal48_unique
#print axioms DOAMGalois.exists_generator_lift


namespace DOAMGalois
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- The lifted generator determines all four actual exponential terms
-- at a nonnegative integral index, not just unspecified 48th roots.
theorem hard_mahler_explicit_twists
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (n : ℕ)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (n:ℚ_[7]))
    (η : L) (hη : η^48 = 1)
    (hclose : ∀ j : Fin 4, ‖hardLambda i j-η^(hardTwistExponent j)‖ < 1) :
    ∀ j : Fin 4,
      (hardLambda i j)^4 * principalInterp ((hardLambda i j)^48) α =
        (hardLambda i j)^n * (η^(hardTwistExponent j))^(4-(n:ℤ)) := by
  intro j
  let lam := hardLambda i j
  let t := η^(hardTwistExponent j)
  have ht48 : t^48 = 1 := by
    change (η^(hardTwistExponent j))^48 = 1
    rw [← pow_mul,mul_comm,pow_mul,hη,one_pow]
  have htNorm : ‖t‖ = 1 := root48_norm _ ht48
  have htn : t ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at htNorm
    exact zero_ne_one htNorm
  let p := lam/t
  have hp : ‖p-1‖ < 1 := by
    change ‖lam/t-1‖ < 1
    rw [show lam/t-1 = (lam-t)/t by field_simp,norm_div,htNorm,div_one]
    exact hclose j
  have hp48 : p^48 = lam^48 := by
    change (lam/t)^48 = lam^48
    rw [div_pow,ht48,div_one]
  have hunit : ‖p^48-1‖ < 1 := by
    rw [hp48]
    exact hard_principal_unit_norm i hi j
  let f := principalInterp (p^48)
  have hf : ‖f α-1‖ < 1 :=
    (interp_near_one _ hunit f (principalInterp_nat _ hunit) α).trans_lt hunit
  have hu : ‖p^4*f α-1‖ < 1 :=
    near_one_mul _ _ ((principal_power_near_one p hp 4).trans_lt hp) hf
  have hv : ‖p^n-1‖ < 1 := (principal_power_near_one p hp n).trans_lt hp
  have hidx : (4:ℚ_[7])+48*(α:ℚ_[7]) = ((n:ℤ):ℚ_[7])/(1:ℕ) := by
    simpa using h
  have H := hard_mahler_power p hunit α (n:ℤ) 1 (by decide) hidx
  have hpowers : (p^4*f α)^48 = (p^n)^48 := by
    change (p^4*principalInterp (p^48) α)^48 = _
    have H' : (p^4*principalInterp (p^48) α)^48 = p^(48*(n:ℤ)) := by
      simpa using H
    rw [H',← pow_mul,← zpow_natCast]
    congr 1
    push_cast
    ring
  have heq : p^4*f α = p^n := principal48_unique _ _ hu hv hpowers
  have hlam : lam = t*p := by dsimp [p]; field_simp
  change lam^4*principalInterp (lam^48) α = lam^n*t^(4-(n:ℤ))
  rw [← hp48]
  change lam^4*f α = lam^n*t^(4-(n:ℤ))
  calc
    _ = t^4*(p^4*f α) := by rw [hlam,mul_pow]; ring
    _ = t^4*p^n := by rw [heq]
    _ = lam^n*t^(4-(n:ℤ)) := by
      rw [show t^(4-(n:ℤ)) = t^4/(t^n) by
        rw [zpow_sub₀ htn]; norm_num]
      dsimp [p]
      rw [div_pow]
      ring

-- All four twists are described by one common lift of g=1+2i.
theorem hard_mahler_common_twist
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (n : ℕ)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (n:ℚ_[7])) :
    ∃ η : L, η^48 = 1 ∧ η^12 = -i ∧
      hardMahlerF i α =
        (n:L) + ∑ j : Fin 4, hardCoeff i j *
          ((hardLambda i j)^n * (η^(hardTwistExponent j))^(4-(n:ℤ))) := by
  obtain ⟨η,hη,_,hc,h12⟩ := exists_generator_lift i hi
  refine ⟨η,hη,h12,?_⟩
  unfold hardMahlerF
  rw [h,map_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hard_mahler_explicit_twists i hi α n h η hη hc j]

end DOAMGalois
#print axioms DOAMGalois.hard_mahler_explicit_twists
#print axioms DOAMGalois.hard_mahler_common_twist


namespace DOAMGalois
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- A residue congruence is preserved under all natural powers.
theorem ultra_near_power
    {L : Type*} [NormedField L] [IsUltrametricDist L]
    (a b : L) (hb : ‖b‖ = 1) (hab : ‖a-b‖ < 1) (k : ℕ) :
    ‖a^k-b^k‖ < 1 := by
  have ha : ‖a‖ ≤ 1 := by
    calc
      ‖a‖ = ‖(a-b)+b‖ := by rw [sub_add_cancel]
      _ ≤ max ‖a-b‖ ‖b‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1 := by rw [hb]; exact max_le hab.le le_rfl
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,
      show a^k*a-b^k*b = (a^k-b^k)*a+b^k*(a-b) by ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    rw [norm_mul,norm_mul,norm_pow,hb,one_pow,one_mul]
    exact max_lt ((mul_le_of_le_one_right (norm_nonneg _) ha).trans_lt ih) hab

-- The two proper maximal divisors of 48 are ruled out explicitly.
theorem hard_generator_order
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [IsUltrametricDist L] (i η : L) (hi : i^2 = -1)
    (hη : η^48 = 1) (h12 : η^12 = -i) (hnear : ‖(1+2*i)-η‖ < 1) :
    IsPrimitiveRoot η 48 := by
  have h24 : η^24 ≠ 1 := by
    rw [show (24:ℕ)=12*2 by decide,pow_mul,h12,neg_sq,hi]
    norm_num
  have h16 : η^16 ≠ 1 := by
    intro he
    have H := ultra_near_power (1+2*i) η (root48_norm η hη) hnear 16
    rw [he] at H
    obtain ⟨_,_,_,hc,_⟩ := hard_generator_certificate i hi
    obtain ⟨a,b,hab⟩ := hc
    have hg : ‖(1+2*i)^16-4‖ < 1 := by
      rw [hab]
      exact gaussian_seven_small i hi a b
    have hs := IsUltrametricDist.norm_add_le_max ((1+2*i)^16-1) (-((1+2*i)^16-4))
    rw [show (1+2*i)^16-1+-((1+2*i)^16-4) = (3:L) by ring,
      norm_neg] at hs
    have h3 : ‖(3:L)‖ = 1 := by
      rw [← map_ofNat (algebraMap ℚ_[7] L),norm_algebraMap']
      exact Padic.norm_natCast_eq_one_iff.mpr (by decide)
    rw [h3] at hs
    exact (not_le_of_gt (max_lt H hg)) hs
  have hord : orderOf η = 48 := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by decide) hη
    intro p hp hd
    have hp48 : p ≤ 48 := Nat.le_of_dvd (by decide) hd
    have hprime48 : ∀ k : Fin 49, k.val.Prime → k.val ∣ 48 →
        k.val = 2 ∨ k.val = 3 := by decide +kernel
    have hp23 : p = 2 ∨ p = 3 := hprime48 ⟨p,by omega⟩ hp hd
    rcases hp23 with rfl | rfl
    · exact h24
    · exact h16
  refine ⟨hη,?_⟩
  intro k hk
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one hk

-- Strengthened version of the already verified common-twist theorem:
-- the common lift is primitive, not merely a 48th root.
theorem hard_mahler_primitive_twist
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (n : ℕ)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (n:ℚ_[7])) :
    ∃ η : L, IsPrimitiveRoot η 48 ∧ η^12 = -i ∧
      hardMahlerF i α =
        (n:L) + ∑ j : Fin 4, hardCoeff i j *
          ((hardLambda i j)^n * (η^(hardTwistExponent j))^(4-(n:ℤ))) := by
  obtain ⟨η,hη,hnear,hc,h12⟩ := exists_generator_lift i hi
  refine ⟨η,hard_generator_order i η hi hη h12 hnear,h12,?_⟩
  unfold hardMahlerF
  rw [h,map_natCast]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hard_mahler_explicit_twists i hi α n h η hη hc j]

-- Work with zeta = eta^2, so the four twist exponents are
-- 17, 23, 20, 20 modulo 24.
def hardTwistExponent24 : Fin 4 → ℕ := ![17,23,20,20]

theorem hard_mahler_primitive_twist24
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (n : ℕ)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (n:ℚ_[7])) :
    ∃ z : L, IsPrimitiveRoot z 24 ∧ z^6 = -i ∧
      hardMahlerF i α =
        (n:L) + ∑ j : Fin 4, hardCoeff i j *
          ((hardLambda i j)^n * (z^(hardTwistExponent24 j))^(4-(n:ℤ))) := by
  obtain ⟨η,hη,h12,H⟩ := hard_mahler_primitive_twist i hi α n h
  refine ⟨η^2,?_,?_,?_⟩
  · exact hη.pow_of_dvd (by decide : (2:ℕ) ≠ 0) (by decide)
  · rw [← pow_mul]
    exact h12
  · rw [H]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hexp : 2*hardTwistExponent24 j = hardTwistExponent j := by
      fin_cases j <;> decide
    rw [← pow_mul,hexp]

-- The minimal polynomial candidate is forced by the order:
-- z^12=-1 and z^4+1 != 0, hence z^8-z^4+1=0.
theorem hard_twist24_polynomial
    {L : Type*} [Field L] [CharZero L] (z : L)
    (hz : IsPrimitiveRoot z 24) : z^8-z^4+1 = 0 := by
  have h12sq : (z^12)^2 = 1 := by
    rw [← pow_mul]
    exact hz.pow_eq_one
  have h12ne : z^12 ≠ 1 := by
    intro h
    have H := hz.dvd_of_pow_eq_one 12 h
    norm_num at H
  have h12 : z^12 = -1 := by
    rcases sq_eq_one_iff.mp h12sq with h|h
    · exact (h12ne h).elim
    · exact h
  have h4 : z^4+1 ≠ 0 := by
    intro h
    have he : z^4 = -1 := eq_neg_of_add_eq_zero_left h
    have H : z^8 = 1 := by
      rw [show (8:ℕ)=4*2 by decide,pow_mul,he]
      norm_num
    have hd := hz.dvd_of_pow_eq_one 8 H
    norm_num at hd
  have H : (z^4+1)*(z^8-z^4+1) = 0 := by
    calc
      _ = z^12+1 := by ring
      _ = 0 := by rw [h12]; ring
  exact (mul_eq_zero.mp H).resolve_left h4

end DOAMGalois
#print axioms DOAMGalois.ultra_near_power
#print axioms DOAMGalois.hard_generator_order
#print axioms DOAMGalois.hard_mahler_primitive_twist
#print axioms DOAMGalois.hard_mahler_primitive_twist24
#print axioms DOAMGalois.hard_twist24_polynomial


namespace DOAMGalois

-- Finite arithmetic in (Z/48Z)[i], represented by its two coordinates.
def twistG48Mul (a b : ZMod 48 × ZMod 48) : ZMod 48 × ZMod 48 :=
  (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)

-- Explicit six-bit square-and-multiply, valid for exponents below 64.
def twistG48Pow (a : ZMod 48 × ZMod 48) (n : ℕ) : ZMod 48 × ZMod 48 :=
  let a2 := twistG48Mul a a
  let a4 := twistG48Mul a2 a2
  let a8 := twistG48Mul a4 a4
  let a16 := twistG48Mul a8 a8
  let a32 := twistG48Mul a16 a16
  let u0 := if n%2=1 then a else (1,0)
  let u1 := if (n/2)%2=1 then a2 else (1,0)
  let u2 := if (n/4)%2=1 then a4 else (1,0)
  let u3 := if (n/8)%2=1 then a8 else (1,0)
  let u4 := if (n/16)%2=1 then a16 else (1,0)
  let u5 := if (n/32)%2=1 then a32 else (1,0)
  twistG48Mul (twistG48Mul (twistG48Mul u0 u1) (twistG48Mul u2 u3))
    (twistG48Mul u4 u5)

-- Constant coordinate of X^k modulo X^8-X^4+1, using X^24=1.
def twistCycloConst48 (k : ℕ) : ZMod 48 :=
  if k%24=0 ∨ k%24=20 then 1
  else if k%24=8 ∨ k%24=12 then -1 else 0

def twistPhase24 (k n : ℕ) : ℕ := (k*(52-n%48))%24

-- For i=-z^6 the constant coordinate of (a+b*i)*z^k
-- is a*C(k)-b*C(k+6).
def twistTermConst48 (ab : ZMod 48 × ZMod 48) (k : ℕ) : ZMod 48 :=
  ab.1*twistCycloConst48 k-ab.2*twistCycloConst48 (k+6)

def hardTwistConst48 (n : ℕ) : ZMod 48 :=
  (n:ZMod 48) +
  twistTermConst48 (twistG48Mul (34,0) (twistG48Pow (8,1) (n%48))) (twistPhase24 17 n) +
  twistTermConst48 (twistG48Mul (34,0) (twistG48Pow (8,-1) (n%48))) (twistPhase24 23 n) +
  twistTermConst48 (twistG48Mul (4,1) (twistG48Pow (-4,7) (n%48))) (twistPhase24 20 n) +
  twistTermConst48 (twistG48Mul (4,-1) (twistG48Pow (-4,-7) (n%48))) (twistPhase24 20 n)

-- These arithmetic certificates alone do not yet identify the
-- quotient-ring reduction of the original algebraic relation.
set_option maxHeartbeats 10000000 in
theorem hard_twist_const48_table :
    ∀ n : Fin 48, hardTwistConst48 n.val = 0 ↔ n.val = 4 := by
  decide +kernel

theorem hard_twist_gauss48_period :
    twistG48Pow (8,1) 48 = (1,0) ∧
    twistG48Pow (8,-1) 48 = (1,0) ∧
    twistG48Pow (-4,7) 48 = (1,0) ∧
    twistG48Pow (-4,-7) 48 = (1,0) := by
  decide +kernel

end DOAMGalois
#print axioms DOAMGalois.hard_twist_const48_table
#print axioms DOAMGalois.hard_twist_gauss48_period


namespace DOAMGalois
open Polynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Use the integral cyclotomic order, not a homomorphism from a field
-- of characteristic zero to a ring of characteristic 48.
def hardPhi24 (R : Type*) [CommRing R] : R[X] := X^8-X^4+1

theorem hard_phi24_eq_cyclotomic :
    hardPhi24 ℤ = cyclotomic 24 ℤ := by
  have H := cyclotomic_expand_eq_cyclotomic (p := 2) (n := 6)
    (by decide : Nat.Prime 2) (by decide : 2 ∣ 6) ℤ
  have H' := cyclotomic_expand_eq_cyclotomic (p := 2) (n := 12)
    (by decide : Nat.Prime 2) (by decide : 2 ∣ 12) ℤ
  change expand ℤ 2 (cyclotomic 6 ℤ) = cyclotomic 12 ℤ at H
  change expand ℤ 2 (cyclotomic 12 ℤ) = cyclotomic 24 ℤ at H'
  rw [← H',← H,cyclotomic_six]
  simp [hardPhi24,map_sub,map_add,map_pow,expand_X] <;> ring

theorem hard_phi24_monic (R : Type*) [CommRing R] [Nontrivial R] :
    (hardPhi24 R).Monic := by
  have h : hardPhi24 R = cyclotomic 24 R := by
    rw [← map_cyclotomic_int,← hard_phi24_eq_cyclotomic]
    simp [hardPhi24]
  rw [h]
  exact cyclotomic.monic 24 R

-- An exact algebraic zero vanishes already in the integral cyclotomic order.
-- The evaluation is injective because Phi_24 is the minimal polynomial.
theorem hard_order_eval_injective
    {L : Type*} [Field L] [CharZero L] (z : L) (hz : IsPrimitiveRoot z 24)
    (hroot : (hardPhi24 ℤ).eval₂ (Int.castRingHom L) z = 0) :
    Function.Injective (AdjoinRoot.lift (Int.castRingHom L) z hroot) := by
  let f := AdjoinRoot.lift (Int.castRingHom L) z hroot
  have hk (x : AdjoinRoot (hardPhi24 ℤ)) (hx : f x = 0) : x = 0 := by
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
    have he : p.aeval z = 0 := by
      change f (AdjoinRoot.mk (hardPhi24 ℤ) p) = 0 at hx
      rw [show f (AdjoinRoot.mk (hardPhi24 ℤ) p) =
        p.eval₂ (Int.castRingHom L) z by exact AdjoinRoot.lift_mk hroot p] at hx
      simpa [aeval_def] using hx
    apply AdjoinRoot.mk_eq_zero.mpr
    have hd := minpoly.isIntegrallyClosed_dvd (hz.isIntegral (by decide : 0 < 24)) he
    rw [hard_phi24_eq_cyclotomic,cyclotomic_eq_minpoly hz (by decide)] 
    exact hd
  intro a b hab
  have H : f (a-b) = 0 := by rw [map_sub,hab,sub_self]
  exact sub_eq_zero.mp (hk _ H)

-- The canonical coefficient reduction is a ring homomorphism on the order.
noncomputable def hardOrderReduce48 :
    AdjoinRoot (hardPhi24 ℤ) →+* AdjoinRoot (hardPhi24 (ZMod 48)) :=
  AdjoinRoot.map (Int.castRingHom (ZMod 48)) _ _ (by
    rw [show (hardPhi24 ℤ).map (Int.castRingHom (ZMod 48)) =
      hardPhi24 (ZMod 48) by simp [hardPhi24]])

-- Replace a negative phase exponent by its canonical natural representative.
theorem hard_phase24_eq
    {L : Type*} [Field L] (z : L) (hz : IsPrimitiveRoot z 24) (k n : ℕ) :
    (z^k)^(4-(n:ℤ)) = z^(twistPhase24 k n) := by
  have hzn : z ≠ 0 := by
    intro h
    have H := hz.pow_eq_one
    rw [h] at H
    norm_num at H
  have hmul : (z^k)^(4-(n:ℤ)) = z^((k:ℤ)*(4-(n:ℤ))) := by
    rw [← zpow_natCast,← zpow_mul]
  rw [hmul,← zpow_natCast]
  have hd : (24:ℤ) ∣ (k:ℤ)*(4-(n:ℤ))-(twistPhase24 k n:ℤ) := by
    unfold twistPhase24
    have hmod : (n%48:ℕ) ≤ 47 := by omega
    have he : ((52-n%48:ℕ):ℤ) = 52-((n%48:ℕ):ℤ) := by
      exact Int.ofNat_sub (by omega)
    rw [Int.natCast_mod,Int.natCast_mul,he,Int.natCast_mod]
    have H : (24:ℤ) ∣ (4-(n:ℤ))-(52-(n:ℤ)%48) := by omega
    obtain ⟨a,ha⟩ := H
    have H' : (24:ℤ) ∣ (k:ℤ)*(4-(n:ℤ))-(k:ℤ)*(52-(n:ℤ)%48) := by
      refine ⟨(k:ℤ)*a,?_⟩
      linear_combination (k:ℤ)*ha
    have H'' : (24:ℤ) ∣ (k:ℤ)*(52-(n:ℤ)%48) -
        ((k:ℤ)*(52-(n:ℤ)%48))%24 := by omega
    have HH := dvd_add H' H''
    convert HH using 1 <;> ring
  have H := (hz.zpow_eq_one_iff_dvd _).mpr hd
  rw [zpow_sub₀ hzn] at H
  exact (div_eq_one_iff_eq (zpow_ne_zero _ hzn)).mp H

-- Ordinary nonnegative powers only; valid over every commutative ring.
def hardRingLambda {R : Type*} [CommRing R] (i : R) : Fin 4 → R :=
  ![8+i,8-i,-4+7*i,-4-7*i]

def hardRingCoeff {R : Type*} [CommRing R] (i : R) : Fin 4 → R :=
  ![34,34,4+i,4-i]

def hardTwistRelation {R : Type*} [CommRing R] (z : R) (n : ℕ) : R :=
  (n:R) + ∑ j : Fin 4, hardRingCoeff (-z^6) j *
    ((hardRingLambda (-z^6) j)^n * z^(twistPhase24 (hardTwistExponent24 j) n))

theorem map_hardTwistRelation
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : R) (n : ℕ) :
    f (hardTwistRelation z n) = hardTwistRelation (f z) n := by
  unfold hardTwistRelation
  rw [map_add,map_natCast,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  fin_cases j <;> simp [hardRingLambda,hardRingCoeff,map_ofNat]

-- This is the actual bridge from the zero equation to the finite order.
theorem hard_twist_zero_reduces48
    {L : Type*} [Field L] [CharZero L] (z : L) (hz : IsPrimitiveRoot z 24)
    (n : ℕ) (hzero : hardTwistRelation z n = 0) :
    hardTwistRelation (AdjoinRoot.root (hardPhi24 (ZMod 48))) n = 0 := by
  have hr : (hardPhi24 ℤ).eval₂ (Int.castRingHom L) z = 0 := by
    simpa [hardPhi24,eval₂_sub,eval₂_add,eval₂_X_pow] using hard_twist24_polynomial z hz
  let f := AdjoinRoot.lift (Int.castRingHom L) z hr
  have hf : f (AdjoinRoot.root (hardPhi24 ℤ)) = z := AdjoinRoot.lift_root hr
  have H : hardTwistRelation (AdjoinRoot.root (hardPhi24 ℤ)) n = 0 := by
    apply hard_order_eval_injective z hz hr
    change f (hardTwistRelation (AdjoinRoot.root (hardPhi24 ℤ)) n) = f 0
    rw [map_hardTwistRelation,hf,hzero,map_zero]
  have H' := congrArg (fun x => hardOrderReduce48 x) H
  rw [map_hardTwistRelation,map_zero] at H'
  simpa [hardOrderReduce48] using H'

theorem hard_mahler_zero_reduces48
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (n : ℕ)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (n:ℚ_[7]))
    (hz : hardMahlerF i α = 0) :
    hardTwistRelation (AdjoinRoot.root (hardPhi24 (ZMod 48))) n = 0 := by
  obtain ⟨z,hz24,hzi,H⟩ := hard_mahler_primitive_twist24 i hi α n h
  apply hard_twist_zero_reduces48 z hz24
  rw [H] at hz
  have hi' : i = -z^6 := by rw [hzi,neg_neg]
  rw [hi'] at hz
  unfold hardTwistRelation
  rw [← hz]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [hard_phase24_eq z hz24]
  fin_cases j <;> rfl

end DOAMGalois
#print axioms DOAMGalois.hard_phi24_eq_cyclotomic
#print axioms DOAMGalois.hard_phi24_monic
#print axioms DOAMGalois.hard_order_eval_injective
#print axioms DOAMGalois.hard_phase24_eq
#print axioms DOAMGalois.map_hardTwistRelation
#print axioms DOAMGalois.hard_twist_zero_reduces48
#print axioms DOAMGalois.hard_mahler_zero_reduces48


namespace DOAMGalois
open Polynomial

abbrev HardOrder48 := AdjoinRoot (hardPhi24 (ZMod 48))
noncomputable def hardZ48 : HardOrder48 := AdjoinRoot.root _
noncomputable def hardI48 : HardOrder48 := -hardZ48^6

theorem hard_z48_equation : hardZ48^8-hardZ48^4+1 = 0 := by
  have H : AdjoinRoot.mk (hardPhi24 (ZMod 48)) (hardPhi24 (ZMod 48)) = 0 := by simp
  change AdjoinRoot.mk (hardPhi24 (ZMod 48)) (X^8-X^4+1) = 0 at H
  simp only [map_add,map_sub,map_pow,AdjoinRoot.mk_X,map_one] at H
  exact H

theorem hard_z48_pow24 : hardZ48^24 = 1 := by
  have H : hardZ48^12+1 = 0 := by
    calc
      _ = (hardZ48^4+1)*(hardZ48^8-hardZ48^4+1) := by ring
      _ = 0 := by rw [hard_z48_equation,mul_zero]
  have h12 : hardZ48^12 = -1 := eq_neg_of_add_eq_zero_left H
  rw [show (24:ℕ)=12*2 by decide,pow_mul,h12]
  norm_num

theorem hard_i48_sq : hardI48^2 = -1 := by
  have H : hardZ48^12+1 = 0 := by
    calc
      _ = (hardZ48^4+1)*(hardZ48^8-hardZ48^4+1) := by ring
      _ = 0 := by rw [hard_z48_equation,mul_zero]
  unfold hardI48
  rw [neg_sq,← pow_mul]
  exact eq_neg_of_add_eq_zero_left H

-- Interpret Gaussian residues inside the quotient ring.
noncomputable def twistG48Eval (a : ZMod 48 × ZMod 48) : HardOrder48 :=
  algebraMap (ZMod 48) HardOrder48 a.1 + algebraMap (ZMod 48) HardOrder48 a.2 * hardI48

theorem twist_eval_mul (a b : ZMod 48 × ZMod 48) :
    twistG48Eval (twistG48Mul a b) = twistG48Eval a * twistG48Eval b := by
  unfold twistG48Eval twistG48Mul
  simp only [map_sub,map_add,map_mul]
  linear_combination -(algebraMap (ZMod 48) HardOrder48 a.2 *
    algebraMap (ZMod 48) HardOrder48 b.2)*hard_i48_sq

theorem twist_eval_pow (a : ZMod 48 × ZMod 48) (n : ℕ) (hn : n < 64) :
    twistG48Eval (twistG48Pow a n) = (twistG48Eval a)^n := by
  let a2 := twistG48Mul a a
  let a4 := twistG48Mul a2 a2
  let a8 := twistG48Mul a4 a4
  let a16 := twistG48Mul a8 a8
  let a32 := twistG48Mul a16 a16
  have h2 : twistG48Eval a2 = (twistG48Eval a)^2 := by dsimp [a2]; rw [twist_eval_mul,pow_two]
  have h4 : twistG48Eval a4 = (twistG48Eval a)^4 := by dsimp only [a4]; rw [twist_eval_mul,h2]; ring
  have h8 : twistG48Eval a8 = (twistG48Eval a)^8 := by dsimp only [a8]; rw [twist_eval_mul,h4]; ring
  have h16 : twistG48Eval a16 = (twistG48Eval a)^16 := by dsimp only [a16]; rw [twist_eval_mul,h8]; ring
  have h32 : twistG48Eval a32 = (twistG48Eval a)^32 := by dsimp only [a32]; rw [twist_eval_mul,h16]; ring
  have h1 : twistG48Eval (1,0) = 1 := by simp [twistG48Eval]
  have hbit (k : ℕ) (x : ZMod 48 × ZMod 48) (hx : twistG48Eval x = (twistG48Eval a)^k)
      (b : ℕ) (hb : b < 2) :
      twistG48Eval (if b=1 then x else (1,0)) = (twistG48Eval a)^(k*b) := by
    have h : b=0 ∨ b=1 := by omega
    rcases h with rfl|rfl <;> simp [hx,h1]
  let u0 := if n%2=1 then a else (1,0)
  let u1 := if (n/2)%2=1 then a2 else (1,0)
  let u2 := if (n/4)%2=1 then a4 else (1,0)
  let u3 := if (n/8)%2=1 then a8 else (1,0)
  let u4 := if (n/16)%2=1 then a16 else (1,0)
  let u5 := if (n/32)%2=1 then a32 else (1,0)
  change twistG48Eval (twistG48Mul (twistG48Mul (twistG48Mul u0 u1) (twistG48Mul u2 u3))
    (twistG48Mul u4 u5)) = _
  have hu0 : twistG48Eval u0 = (twistG48Eval a)^(1*(n%2)) :=
    hbit 1 a (by simp) _ (by omega)
  have hu1 : twistG48Eval u1 = (twistG48Eval a)^(2*((n/2)%2)) := hbit 2 a2 h2 _ (by omega)
  have hu2 : twistG48Eval u2 = (twistG48Eval a)^(4*((n/4)%2)) := hbit 4 a4 h4 _ (by omega)
  have hu3 : twistG48Eval u3 = (twistG48Eval a)^(8*((n/8)%2)) := hbit 8 a8 h8 _ (by omega)
  have hu4 : twistG48Eval u4 = (twistG48Eval a)^(16*((n/16)%2)) := hbit 16 a16 h16 _ (by omega)
  have hu5 : twistG48Eval u5 = (twistG48Eval a)^(32*((n/32)%2)) := hbit 32 a32 h32 _ (by omega)
  simp only [twist_eval_mul,hu0,hu1,hu2,hu3,hu4,hu5,← pow_add]
  congr 1
  omega

end DOAMGalois
#print axioms DOAMGalois.hard_z48_equation
#print axioms DOAMGalois.hard_z48_pow24
#print axioms DOAMGalois.hard_i48_sq
#print axioms DOAMGalois.twist_eval_mul
#print axioms DOAMGalois.twist_eval_pow


namespace DOAMGalois
open Polynomial
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance : Fact (1 < (48:ℕ)) := ⟨by decide⟩

noncomputable def hardConst48 (x : HardOrder48) : ZMod 48 :=
  (AdjoinRoot.modByMonicHom (hard_phi24_monic (ZMod 48)) x).coeff 0

theorem hard_const48_add (x y : HardOrder48) :
    hardConst48 (x+y) = hardConst48 x+hardConst48 y := by
  simp [hardConst48,coeff_add]

theorem hard_const48_sub (x y : HardOrder48) :
    hardConst48 (x-y) = hardConst48 x-hardConst48 y := by
  simp [hardConst48,coeff_sub]

theorem hard_const48_neg (x : HardOrder48) :
    hardConst48 (-x) = -hardConst48 x := by simp [hardConst48]

theorem hard_const48_scale (a : ZMod 48) (x : HardOrder48) :
    hardConst48 (algebraMap (ZMod 48) HardOrder48 a * x) = a*hardConst48 x := by
  rw [← Algebra.smul_def]
  simp [hardConst48,coeff_smul,smul_eq_mul]

theorem hard_phi24_degree :
    (hardPhi24 (ZMod 48)).degree = 8 := by
  have H := hard_phi24_eq_cyclotomic
  have he : hardPhi24 (ZMod 48) = cyclotomic 24 (ZMod 48) := by
    rw [← map_cyclotomic_int,← H]
    simp [hardPhi24]
  rw [he,degree_cyclotomic]
  decide +kernel

theorem hard_const48_small (k : ℕ) (hk : k < 8) :
    hardConst48 (hardZ48^k) = if k=0 then 1 else 0 := by
  have hd : (X^k : (ZMod 48)[X]).degree < (hardPhi24 (ZMod 48)).degree := by
    rw [degree_X_pow,hard_phi24_degree]
    exact_mod_cast hk
  have hm : (X^k : (ZMod 48)[X]) %ₘ hardPhi24 (ZMod 48) = X^k :=
    (modByMonic_eq_self_iff (hard_phi24_monic (ZMod 48))).mpr hd
  unfold hardConst48 hardZ48
  rw [← AdjoinRoot.mk_X,← map_pow,AdjoinRoot.modByMonicHom_mk,hm,coeff_X_pow]
  by_cases h : k=0 <;> simp [h,eq_comm]

theorem hard_const48_one : hardConst48 1 = 1 := by
  simpa using hard_const48_small 0 (by decide)

theorem hard_const48_zpow (k : ℕ) :
    hardConst48 (hardZ48^k) = twistCycloConst48 k := by
  have h12 : hardZ48^12 = -1 := by
    have H : hardZ48^12+1 = 0 := by
      calc
        _ = (hardZ48^4+1)*(hardZ48^8-hardZ48^4+1) := by ring
        _ = 0 := by rw [hard_z48_equation,mul_zero]
    exact eq_neg_of_add_eq_zero_left H
  have h8 : hardZ48^8 = hardZ48^4-1 := by linear_combination hard_z48_equation
  have hmid (r : ℕ) (hr : r < 4) :
      hardConst48 (hardZ48^(8+r)) = if r=0 then -1 else 0 := by
    rw [pow_add,h8,sub_mul,one_mul,← pow_add,hard_const48_sub,
      hard_const48_small (4+r) (by omega),hard_const48_small r (by omega)]
    have hne : 4+r ≠ 0 := by omega
    by_cases h : r=0 <;> simp [h,hne]
  have hper : hardZ48^k = hardZ48^(k%24) := by
    conv_lhs => rw [← Nat.mod_add_div k 24,pow_add,pow_mul,hard_z48_pow24,one_pow,mul_one]
  rw [hper]
  let r := k%24
  have hr : r < 24 := Nat.mod_lt _ (by decide)
  have he : k%24 = r := rfl
  change hardConst48 (hardZ48^r) =
    (if r=0 ∨ r=20 then 1 else if r=8 ∨ r=12 then -1 else 0)
  interval_cases r
  · rw [hard_const48_small 0 (by decide)] <;> decide +kernel
  · rw [hard_const48_small 1 (by decide)] <;> decide +kernel
  · rw [hard_const48_small 2 (by decide)] <;> decide +kernel
  · rw [hard_const48_small 3 (by decide)] <;> decide +kernel
  · rw [hard_const48_small 4 (by decide)] <;> decide +kernel
  · rw [hard_const48_small 5 (by decide)] <;> decide +kernel
  · rw [hard_const48_small 6 (by decide)] <;> decide +kernel
  · rw [hard_const48_small 7 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(8+0)) = _; rw [hmid 0 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(8+1)) = _; rw [hmid 1 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(8+2)) = _; rw [hmid 2 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(8+3)) = _; rw [hmid 3 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(12+0)) = _; rw [pow_add,h12,neg_one_mul,hard_const48_neg,hard_const48_small 0 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(12+1)) = _; rw [pow_add,h12,neg_one_mul,hard_const48_neg,hard_const48_small 1 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(12+2)) = _; rw [pow_add,h12,neg_one_mul,hard_const48_neg,hard_const48_small 2 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(12+3)) = _; rw [pow_add,h12,neg_one_mul,hard_const48_neg,hard_const48_small 3 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(12+4)) = _; rw [pow_add,h12,neg_one_mul,hard_const48_neg,hard_const48_small 4 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(12+5)) = _; rw [pow_add,h12,neg_one_mul,hard_const48_neg,hard_const48_small 5 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(12+6)) = _; rw [pow_add,h12,neg_one_mul,hard_const48_neg,hard_const48_small 6 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(12+7)) = _; rw [pow_add,h12,neg_one_mul,hard_const48_neg,hard_const48_small 7 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(12+(8+0))) = _; rw [pow_add,h12,neg_one_mul,hard_const48_neg,hmid 0 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(12+(8+1))) = _; rw [pow_add,h12,neg_one_mul,hard_const48_neg,hmid 1 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(12+(8+2))) = _; rw [pow_add,h12,neg_one_mul,hard_const48_neg,hmid 2 (by decide)] <;> decide +kernel
  · change hardConst48 (hardZ48^(12+(8+3))) = _; rw [pow_add,h12,neg_one_mul,hard_const48_neg,hmid 3 (by decide)] <;> decide +kernel

theorem hard_const48_term (ab : ZMod 48 × ZMod 48) (k : ℕ) :
    hardConst48 (twistG48Eval ab * hardZ48^k) = twistTermConst48 ab k := by
  unfold twistG48Eval twistTermConst48 hardI48
  rw [show (algebraMap (ZMod 48) HardOrder48 ab.1 +
      algebraMap (ZMod 48) HardOrder48 ab.2 * (-hardZ48^6)) * hardZ48^k =
      algebraMap (ZMod 48) HardOrder48 ab.1 * hardZ48^k -
      algebraMap (ZMod 48) HardOrder48 ab.2 * hardZ48^(k+6) by rw [pow_add]; ring]
  rw [hard_const48_sub,hard_const48_scale,hard_const48_scale,
    hard_const48_zpow,hard_const48_zpow]

theorem hard_ring_lambda48 (j : Fin 4) :
    (hardRingLambda hardI48 j)^48 = 1 := by
  obtain ⟨a,b,c,d⟩ := hard_twist_gauss48_period
  have h1 : twistG48Eval (1,0) = 1 := by simp [twistG48Eval]
  have H0 := twist_eval_pow (8,1) 48 (by decide)
  have H1 := twist_eval_pow (8,-1) 48 (by decide)
  have H2 := twist_eval_pow (-4,7) 48 (by decide)
  have H3 := twist_eval_pow (-4,-7) 48 (by decide)
  rw [a,h1] at H0
  rw [b,h1] at H1
  rw [c,h1] at H2
  rw [d,h1] at H3
  fin_cases j
  · simpa [hardRingLambda,twistG48Eval,map_ofNat] using H0.symm
  · simpa [hardRingLambda,twistG48Eval,sub_eq_add_neg,map_ofNat] using H1.symm
  · simpa [hardRingLambda,twistG48Eval,map_ofNat] using H2.symm
  · simpa [hardRingLambda,twistG48Eval,sub_eq_add_neg,map_ofNat] using H3.symm

-- Exact connection of the previous finite arithmetic table to the order.
theorem hard_const48_relation (n : ℕ) :
    hardConst48 (hardTwistRelation hardZ48 n) = hardTwistConst48 n := by
  have hp (j : Fin 4) : (hardRingLambda hardI48 j)^n =
      (hardRingLambda hardI48 j)^(n%48) := by
    conv_lhs => rw [← Nat.mod_add_div n 48,pow_add,pow_mul,hard_ring_lambda48,one_pow,mul_one]
  have hn : n%48 < 64 := by omega
  have hnat : hardConst48 (n:HardOrder48) = (n:ZMod 48) := by
    rw [← map_natCast (algebraMap (ZMod 48) HardOrder48),
      ← mul_one (algebraMap (ZMod 48) HardOrder48 (n:ZMod 48)),
      hard_const48_scale,hard_const48_one,mul_one]
  have h0 := twist_eval_pow (8,1) (n%48) hn
  have h1 := twist_eval_pow (8,-1) (n%48) hn
  have h2 := twist_eval_pow (-4,7) (n%48) hn
  have h3 := twist_eval_pow (-4,-7) (n%48) hn
  have hl0 : twistG48Eval (8,1) = hardRingLambda hardI48 0 := by simp [twistG48Eval,hardRingLambda,map_ofNat]
  have hl1 : twistG48Eval (8,-1) = hardRingLambda hardI48 1 := by simp [twistG48Eval,hardRingLambda,sub_eq_add_neg,map_ofNat]
  have hl2 : twistG48Eval (-4,7) = hardRingLambda hardI48 2 := by simp [twistG48Eval,hardRingLambda,map_ofNat]
  have hl3 : twistG48Eval (-4,-7) = hardRingLambda hardI48 3 := by simp [twistG48Eval,hardRingLambda,sub_eq_add_neg,map_ofNat]
  have hc0 : twistG48Eval (34,0) = hardRingCoeff hardI48 0 := by simp [twistG48Eval,hardRingCoeff,map_ofNat]
  have hc1 : twistG48Eval (34,0) = hardRingCoeff hardI48 1 := by simp [twistG48Eval,hardRingCoeff,map_ofNat]
  have hc2 : twistG48Eval (4,1) = hardRingCoeff hardI48 2 := by simp [twistG48Eval,hardRingCoeff,map_ofNat]
  have hc3 : twistG48Eval (4,-1) = hardRingCoeff hardI48 3 := by simp [twistG48Eval,hardRingCoeff,sub_eq_add_neg,map_ofNat]
  have H (j : Fin 4) (a c : ZMod 48 × ZMod 48)
      (ha : twistG48Eval a = hardRingLambda hardI48 j)
      (hc : twistG48Eval c = hardRingCoeff hardI48 j) :
      hardConst48 (hardRingCoeff hardI48 j *
        ((hardRingLambda hardI48 j)^n * hardZ48^(twistPhase24 (hardTwistExponent24 j) n))) =
      twistTermConst48 (twistG48Mul c (twistG48Pow a (n%48)))
        (twistPhase24 (hardTwistExponent24 j) n) := by
    rw [← hard_const48_term,twist_eval_mul,twist_eval_pow a _ hn,ha,hc,hp]
    congr 1
    ring
  unfold hardTwistRelation
  change hardConst48 ((n:HardOrder48) + ∑ j : Fin 4, hardRingCoeff hardI48 j *
    ((hardRingLambda hardI48 j)^n * hardZ48^(twistPhase24 (hardTwistExponent24 j) n))) = _
  rw [Fin.sum_univ_four]
  simp only [hard_const48_add,hnat]
  rw [H 0 (8,1) (34,0) hl0 hc0,H 1 (8,-1) (34,0) hl1 hc1,
    H 2 (-4,7) (4,1) hl2 hc2,H 3 (-4,-7) (4,-1) hl3 hc3]
  unfold hardTwistConst48
  have hE0 : hardTwistExponent24 0 = 17 := rfl
  have hE1 : hardTwistExponent24 1 = 23 := rfl
  have hE2 : hardTwistExponent24 2 = 20 := rfl
  have hE3 : hardTwistExponent24 3 = 20 := rfl
  rw [hE0,hE1,hE2,hE3] <;> ring

theorem hard_twist_const48_period (n : ℕ) :
    hardTwistConst48 n = hardTwistConst48 (n%48) := by
  unfold hardTwistConst48 twistPhase24
  simp only [Nat.mod_mod,ZMod.natCast_mod]

-- Final bridge: zero in the quotient forces the single residue class.
theorem hard_mahler_integer_mod48
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (n : ℕ)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (n:ℚ_[7]))
    (hz : hardMahlerF i α = 0) : n%48 = 4 := by
  have H := hard_mahler_zero_reduces48 i hi α n h hz
  change hardTwistRelation hardZ48 n = 0 at H
  have hc := hard_const48_relation n
  rw [H] at hc
  have hc0 : hardConst48 0 = 0 := by simp [hardConst48]
  rw [hc0,hard_twist_const48_period] at hc
  exact (hard_twist_const48_table ⟨n%48,Nat.mod_lt _ (by decide)⟩).mp hc.symm

end DOAMGalois
#print axioms DOAMGalois.hard_const48_add
#print axioms DOAMGalois.hard_const48_sub
#print axioms DOAMGalois.hard_const48_neg
#print axioms DOAMGalois.hard_const48_scale
#print axioms DOAMGalois.hard_phi24_degree
#print axioms DOAMGalois.hard_const48_small
#print axioms DOAMGalois.hard_const48_one
#print axioms DOAMGalois.hard_const48_zpow
#print axioms DOAMGalois.hard_const48_term
#print axioms DOAMGalois.hard_ring_lambda48
#print axioms DOAMGalois.hard_const48_relation
#print axioms DOAMGalois.hard_twist_const48_period
#print axioms DOAMGalois.hard_mahler_integer_mod48


namespace DOAMGalois
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Connect to the ORIGINAL integer sequence in HardABCBridge,
-- not a second definition of the recurrence.
def hardEvalG {L : Type*} [Field L] (i : L) (a : GlobalSeparation.G) : L :=
  (a.re:L)+(a.im:L)*i

theorem hard_evalG_mul {L : Type*} [Field L] [CharZero L]
    (i : L) (hi : i^2 = -1) (a b : GlobalSeparation.G) :
    hardEvalG i (GlobalSeparation.mul a b) = hardEvalG i a * hardEvalG i b := by
  simp only [hardEvalG,GlobalSeparation.mul,Int.cast_add,Int.cast_sub,Int.cast_mul]
  linear_combination -((a.im:L)*(b.im:L))*hi

theorem hard_evalG_pow {L : Type*} [Field L] [CharZero L]
    (i : L) (hi : i^2 = -1) (a : GlobalSeparation.G) (n : ℕ) :
    hardEvalG i (GlobalSeparation.gp a n) = (hardEvalG i a)^n := by
  induction n with
  | zero => simp [GlobalSeparation.gp,hardEvalG]
  | succ n ih =>
    rw [GlobalSeparation.gp,hard_evalG_mul i hi,ih,pow_succ]

theorem hard_closed_form {L : Type*} [Field L] [CharZero L]
    (i : L) (hi : i^2 = -1) (n : ℕ) :
    (GlobalSeparation.hard n:L) =
      (n:L) + ∑ j : Fin 4, hardCoeff i j * (hardLambda i j)^n := by
  let a := GlobalSeparation.gp ⟨8,1⟩ n
  let b := GlobalSeparation.gp ⟨-4,7⟩ n
  have ha : hardEvalG i a = (8+i)^n := by
    simpa [a,hardEvalG] using hard_evalG_pow i hi ⟨8,1⟩ n
  have hac : hardEvalG i (GlobalSeparation.conj a) = (8-i)^n := by
    rw [show GlobalSeparation.conj a = GlobalSeparation.gp ⟨8,-1⟩ n by
      exact (GlobalSeparation.gp_conj_g ⟨8,1⟩ n).symm]
    simpa [hardEvalG,sub_eq_add_neg] using hard_evalG_pow i hi ⟨8,-1⟩ n
  have hb : hardEvalG i b = (-4+7*i)^n := by
    simpa [b,hardEvalG] using hard_evalG_pow i hi ⟨-4,7⟩ n
  have hbc : hardEvalG i (GlobalSeparation.conj b) = (-4-7*i)^n := by
    rw [show GlobalSeparation.conj b = GlobalSeparation.gp ⟨-4,-7⟩ n by
      exact (GlobalSeparation.gp_conj_g ⟨-4,7⟩ n).symm]
    simpa [hardEvalG,sub_eq_add_neg] using hard_evalG_pow i hi ⟨-4,-7⟩ n
  rw [Fin.sum_univ_four]
  change (GlobalSeparation.hard n:L) =
    (n:L)+(34*(8+i)^n+34*(8-i)^n+(4+i)*(-4+7*i)^n+(4-i)*(-4-7*i)^n)
  rw [← ha,← hac,← hb,← hbc]
  change (((n:ℤ)+68*a.re+2*(GlobalSeparation.mul ⟨4,1⟩ b).re : ℤ):L) = _
  simp [hardEvalG,GlobalSeparation.mul,GlobalSeparation.conj] <;> push_cast <;>
    ring_nf <;> rw [hi] <;> ring

-- Ordinary natural zeros are also in the single class modulo 48.
theorem hard_ordinary_table48 :
    ∀ r : Fin 48, DOAMFinitePrefix.mhard 48 r.val = 0 ↔ r.val = 4 := by
  decide +kernel

theorem hard_ordinary_zero_mod48 (n : ℕ) (hz : GlobalSeparation.hard n = 0) :
    n%48 = 4 := by
  have H := DOAMFinitePrefix.period_reduce_zero 48 48 n (by decide)
    (DOAMFinitePrefix.close_of_mod 48 ⟨8,1⟩ 48 (by decide +kernel) (by decide))
    (DOAMFinitePrefix.close_of_mod 48 ⟨-4,7⟩ 48 (by decide +kernel) (by decide)) hz
  exact (hard_ordinary_table48 ⟨n%48,Nat.mod_lt _ (by decide)⟩).mp H

theorem hard_mahler_nat_eq_original
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (k : ℕ) :
    hardMahlerF i (k:ℤ_[7]) = (GlobalSeparation.hard (4+48*k):L) := by
  rw [hard_mahler_nat i hi,hard_closed_form i hi]

theorem hard_mahler_nat_zero_iff
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (k : ℕ) :
    hardMahlerF i (k:ℤ_[7]) = 0 ↔ GlobalSeparation.hard (4+48*k) = 0 := by
  rw [hard_mahler_nat_eq_original i hi]
  exact Int.cast_eq_zero

-- The two congruences locate every integral zero on one CRT progression.
theorem hard_mahler_nat_index_reduction
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (n : ℕ)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (n:ℚ_[7]))
    (hz : hardMahlerF i α = 0) :
    ∃ k : ℕ, n=4+48*k ∧ α=(k:ℤ_[7]) ∧
      GlobalSeparation.hard n=0 ∧ n%336=100 := by
  have h48 := hard_mahler_integer_mod48 i hi α n h hz
  have h7 := hard_mahler_integer_residue i hi α (n:ℤ) (by simpa using h) hz
  have h7n : n%7=2 := by omega
  have h336 : n%336=100 := by omega
  let k := n/48
  have hk : n=4+48*k := by dsimp [k]; omega
  have he : (n:ℚ_[7]) = 4+48*(k:ℚ_[7]) := by
    exact_mod_cast hk
  have hα : α=(k:ℤ_[7]) := by
    apply Subtype.coe_injective
    change (α:ℚ_[7]) = ((k:ℤ_[7]):ℚ_[7])
    rw [PadicInt.coe_natCast]
    have H : (48:ℚ_[7])*((α:ℚ_[7])-(k:ℚ_[7])) = 0 := by
      linear_combination h + he
    exact sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left (by norm_num))
  have hz' : hardMahlerF i (k:ℤ_[7])=0 := by simpa only [hα] using hz
  refine ⟨k,hk,hα,?_,h336⟩
  rw [hk]
  exact (hard_mahler_nat_zero_iff i hi k).mp hz'

-- A rational index has no nontrivial denominator at a zero.
theorem hard_mahler_rational_index_reduction
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (A : ℤ) (B : ℕ) (hB : 0 < B)
    (h : (4:ℚ_[7]) + 48*(α:ℚ_[7]) = (A:ℚ_[7])/(B:ℚ_[7]))
    (hz : hardMahlerF i α = 0) :
    ∃ n k : ℕ, (A:ℤ)=(B:ℤ)*(n:ℤ) ∧ n=4+48*k ∧ α=(k:ℤ_[7]) ∧
      GlobalSeparation.hard n=0 ∧ n%336=100 := by
  have hd : (B:ℤ) ∣ A := by
    by_contra hn
    exact hard_mahler_no_nonintegral_zero i hi α A B hB hn h hz
  obtain ⟨m,hm⟩ := hd
  have hBq : (B:ℚ_[7]) ≠ 0 := by exact_mod_cast hB.ne'
  have hmidx : (4:ℚ_[7])+48*(α:ℚ_[7]) = (m:ℚ_[7]) := by
    rw [h,hm,Int.cast_mul,Int.cast_natCast]
    exact (div_eq_iff hBq).mpr (mul_comm _ _)
  have hmpos := hard_mahler_positive_integer_zero i hi α m hmidx hz
  let n := m.toNat
  have hn : (n:ℤ)=m := Int.toNat_of_nonneg hmpos.le
  have hnidx : (4:ℚ_[7])+48*(α:ℚ_[7]) = (n:ℚ_[7]) := by
    rw [hmidx,← hn,Int.cast_natCast]
  obtain ⟨k,hk,hα,hu,hr⟩ := hard_mahler_nat_index_reduction i hi α n hnidx hz
  exact ⟨n,k,by rw [hn,← hm],hk,hα,hu,hr⟩

-- At a zero, rationality of alpha is equivalent to being an ordinary
-- nonnegative integer parameter of the original recurrence.
theorem hard_mahler_rational_zero_iff
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) :
    (hardMahlerF i α=0 ∧ ∃ q : ℚ, (q:ℚ_[7])=(α:ℚ_[7])) ↔
      ∃ k : ℕ, α=(k:ℤ_[7]) ∧ GlobalSeparation.hard (4+48*k)=0 ∧
        (4+48*k)%336=100 := by
  constructor
  · rintro ⟨hz,q,hq⟩
    let x : ℚ := 4+48*q
    have hx : (4:ℚ_[7])+48*(α:ℚ_[7]) = (x:ℚ_[7]) := by
      simp only [x,Rat.cast_add,Rat.cast_mul,Rat.cast_ofNat,hq]
    have hfrac : (4:ℚ_[7])+48*(α:ℚ_[7]) = (x.num:ℚ_[7])/(x.den:ℚ_[7]) := by
      exact hx.trans (Rat.cast_def x)
    obtain ⟨n,k,_,hn,hα,hu,hr⟩ :=
      hard_mahler_rational_index_reduction i hi α x.num x.den x.den_pos hfrac hz
    exact ⟨k,hα,by rwa [← hn],by rwa [← hn]⟩
  · rintro ⟨k,rfl,hk,_⟩
    refine ⟨(hard_mahler_nat_zero_iff i hi k).mpr hk,⟨(k:ℚ),?_⟩⟩
    simp

-- Existence equivalence for ALL natural indices, not just for a selected
-- residue class. This statement does not assert that a zero exists.
theorem hard_rational_zero_exists_iff
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    (i : L) (hi : i^2 = -1) :
    (∃ α : ℤ_[7], hardMahlerF i α=0 ∧ ∃ q : ℚ, (q:ℚ_[7])=(α:ℚ_[7])) ↔
      ∃ n : ℕ, GlobalSeparation.hard n=0 := by
  constructor
  · rintro ⟨α,h⟩
    obtain ⟨k,_,hk,_⟩ := (hard_mahler_rational_zero_iff i hi α).mp h
    exact ⟨4+48*k,hk⟩
  · rintro ⟨n,hn⟩
    have h48 := hard_ordinary_zero_mod48 n hn
    let k := n/48
    have hk : n=4+48*k := by dsimp [k]; omega
    refine ⟨(k:ℤ_[7]),(hard_mahler_nat_zero_iff i hi k).mpr (by rwa [← hk]),(k:ℚ),?_⟩
    simp

end DOAMGalois
#print axioms DOAMGalois.hard_evalG_mul
#print axioms DOAMGalois.hard_evalG_pow
#print axioms DOAMGalois.hard_closed_form
#print axioms DOAMGalois.hard_ordinary_table48
#print axioms DOAMGalois.hard_ordinary_zero_mod48
#print axioms DOAMGalois.hard_mahler_nat_eq_original
#print axioms DOAMGalois.hard_mahler_nat_zero_iff
#print axioms DOAMGalois.hard_mahler_nat_index_reduction
#print axioms DOAMGalois.hard_mahler_rational_index_reduction
#print axioms DOAMGalois.hard_mahler_rational_zero_iff
#print axioms DOAMGalois.hard_rational_zero_exists_iff


namespace DOAMGalois
open scoped NNReal
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- A uniform ultrametric bound for finite sums.
theorem hard_ultra_sum_le {L ι : Type*} [NormedField L] [IsUltrametricDist L]
    (s : Finset ι) (f : ι → L) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ j ∈ s, ‖f j‖ ≤ c) : ‖∑ j ∈ s, f j‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem hard_norm_seven {L : Type*} [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[7] L] : ‖(7:L)‖ = (1:ℝ)/7 := by
  rw [← map_ofNat (algebraMap ℚ_[7] L),norm_algebraMap']
  simpa [one_div] using (Padic.norm_p (p:=7))

theorem hard_norm_fortyeight {L : Type*} [NormedField L] [CharZero L]
    [NormedAlgebra ℚ_[7] L] : ‖(48:L)‖ = 1 := by
  rw [← map_ofNat (algebraMap ℚ_[7] L),norm_algebraMap']
  exact Padic.norm_natCast_eq_one_iff.mpr (by decide)

-- Quantitative version of the already verified Gaussian congruence.
theorem hard_principal_unit_le_seventh
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [IsUltrametricDist L] (i : L) (hi : i^2 = -1) (j : Fin 4) :
    ‖(hardLambda i j)^48-1‖ ≤ (1:ℝ)/7 := by
  obtain ⟨a,b,hab⟩ := hard_principal_unit_certificate i hi j
  have hnInt (z : ℤ) : ‖(z:L)‖ ≤ 1 := by
    rw [← map_intCast (algebraMap ℚ_[7] L),norm_algebraMap']
    exact Padic.norm_int_le_one z
  have hni : ‖i‖ ≤ 1 := by
    have H := congrArg (fun z : L => ‖z‖) hi
    rw [norm_pow,norm_neg,norm_one] at H
    nlinarith [norm_nonneg i]
  rw [hab]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  apply max_le
  · rw [norm_mul,hard_norm_seven]
    nlinarith [hnInt a,norm_nonneg (a:L)]
  · rw [norm_mul,norm_mul,hard_norm_seven]
    calc
      (1/7:ℝ)*‖(b:L)‖*‖i‖ ≤ (1/7:ℝ)*‖(b:L)‖ :=
        mul_le_of_le_one_right (by positivity) hni
      _ ≤ 1/7 := by nlinarith [hnInt b,norm_nonneg (b:L)]

-- One seventh-power step contracts a principal unit by at least 1/7.
-- Use the geometric sum instead of a formal p-adic logarithm.
theorem hard_principal_pow_seven
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [IsUltrametricDist L] (q : L) (hq : ‖q-1‖ ≤ (1:ℝ)/7) :
    ‖q^7-1‖ ≤ ((1:ℝ)/7)*‖q-1‖ := by
  let S : L := ∑ k ∈ Finset.range 7, q^k
  have hsum : ‖S-(7:L)‖ ≤ (1:ℝ)/7 := by
    have H := hard_ultra_sum_le (Finset.range 7) (fun k : ℕ => q^k-1)
      (1/7) (by norm_num) (fun k _ =>
        (principal_power_near_one q (hq.trans_lt (by norm_num)) k).trans hq)
    simpa [S,Finset.sum_sub_distrib] using H
  have hS : ‖S‖ ≤ (1:ℝ)/7 := by
    calc
      ‖S‖ = ‖(S-7)+7‖ := by rw [sub_add_cancel]
      _ ≤ max ‖S-7‖ ‖(7:L)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ ≤ 1/7 := by rw [hard_norm_seven]; exact max_le hsum le_rfl
  have hp := geom_sum_mul q 7
  change S*(q-1) = q^7-1 at hp
  rw [← hp,norm_mul]
  exact mul_le_mul_of_nonneg_right hS (norm_nonneg _)

theorem hard_principal_pow_seven_iter
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [IsUltrametricDist L] (q : L) (hq : ‖q-1‖ ≤ (1:ℝ)/7) (m : ℕ) :
    ‖q^(7^m)-1‖ ≤ ((1:ℝ)/7)^m*‖q-1‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hqm : ‖q^(7^m)-1‖ ≤ (1:ℝ)/7 := by
      exact ih.trans ((mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/7) (by norm_num) )).trans hq)
    rw [pow_succ (7:ℕ),pow_mul]
    calc
      _ ≤ (1/7:ℝ)*‖q^(7^m)-1‖ := hard_principal_pow_seven _ hqm
      _ ≤ (1/7:ℝ)*(((1:ℝ)/7)^m*‖q-1‖) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

-- Interpolation is Lipschitz with its principal-unit constant.
theorem hard_interp_lipschitz_zero
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (q : L) (hq : ‖q-1‖ ≤ (1:ℝ)/7) (x : ℤ_[7]) :
    ‖principalInterp q x-1‖ ≤ ‖q-1‖*‖x‖ := by
  have hq' := hq.trans_lt (by norm_num : (1:ℝ)/7 < 1)
  have hf := principalInterp_nat q hq'
  by_cases hx : x=0
  · rw [hx,show principalInterp q 0 = 1 by simpa using hf 0]
    simp
  let m := x.valuation
  have hn : ‖x‖ = (7:ℝ)^(-(m:ℤ)) := PadicInt.norm_eq_zpow_neg_valuation hx
  have hmem : x ∈ (Ideal.span {(7:ℤ_[7])^m} : Ideal ℤ_[7]) := by
    apply (PadicInt.norm_le_pow_iff_mem_span_pow x m).mp
    rw [hn]
    norm_num
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hmem
  have hnormb := interp_near_one q hq' _ hf b
  have he : principalInterp q x = (principalInterp q b)^(7^m) := by
    rw [hb]
    have H := interp_mul_nat q _ hf (7^m) b
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using H
  have h7b : ‖principalInterp q b-1‖ ≤ (1:ℝ)/7 := hnormb.trans hq
  rw [he,hn,zpow_neg,zpow_natCast,← inv_pow]
  calc
    _ ≤ ((1:ℝ)/7)^m*‖principalInterp q b-1‖ :=
      hard_principal_pow_seven_iter _ h7b m
    _ ≤ ((1:ℝ)/7)^m*‖q-1‖ := mul_le_mul_of_nonneg_left hnormb (by positivity)
    _ = _ := by rw [one_div,mul_comm]

theorem hard_interp_lipschitz
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (q : L) (hq : ‖q-1‖ ≤ (1:ℝ)/7) (x y : ℤ_[7]) :
    ‖principalInterp q x-principalInterp q y‖ ≤ (1/7:ℝ)*‖x-y‖ := by
  have hq' := hq.trans_lt (by norm_num : (1:ℝ)/7 < 1)
  have hf := principalInterp_nat q hq'
  have hy : ‖principalInterp q y‖ = 1 :=
    near_one_norm _ ((interp_near_one q hq' _ hf y).trans_lt hq')
  have H := interp_add q _ hf y (x-y)
  rw [show y+(x-y)=x by ring] at H
  rw [show principalInterp q x-principalInterp q y =
    principalInterp q y*(principalInterp q (x-y)-1) by rw [H]; ring,norm_mul,hy,one_mul]
  exact (hard_interp_lipschitz_zero q hq (x-y)).trans
    (mul_le_mul_of_nonneg_right hq (norm_nonneg _))

noncomputable def hardExpPart
    {L : Type*} [NormedField L] [Algebra ℤ_[7] L]
    [IsBoundedSMul ℤ_[7] L] (i : L) (x : ℤ_[7]) : L :=
  ∑ j : Fin 4, hardCoeff i j *
    ((hardLambda i j)^4 * principalInterp ((hardLambda i j)^48) x)

theorem hard_exp_part_lipschitz
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (x y : ℤ_[7]) :
    ‖hardExpPart i x-hardExpPart i y‖ ≤ (1/7:ℝ)*‖x-y‖ := by
  obtain ⟨hc,hl⟩ := hard_padic_coeff_norms i hi
  unfold hardExpPart
  rw [← Finset.sum_sub_distrib]
  apply hard_ultra_sum_le _ _ _ (by positivity)
  intro j _
  let lam := hardLambda i j
  let q := lam^48
  have hf := hard_interp_lipschitz q (hard_principal_unit_le_seventh i hi j) x y
  have hp : ‖lam‖^4 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hl j)
  change ‖hardCoeff i j*(lam^4*principalInterp q x)-
    hardCoeff i j*(lam^4*principalInterp q y)‖ ≤ _
  rw [show hardCoeff i j*(lam^4*principalInterp q x)-
    hardCoeff i j*(lam^4*principalInterp q y) =
      hardCoeff i j*(lam^4*(principalInterp q x-principalInterp q y)) by ring,
      norm_mul,norm_mul,norm_pow]
  calc
    _ ≤ 1*(1*‖principalInterp q x-principalInterp q y‖) :=
      mul_le_mul (hc j) (mul_le_mul_of_nonneg_right hp (norm_nonneg _))
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)) (by norm_num)
    _ ≤ _ := by simpa using hf

-- Instantiate all previously abstract field assumptions in Mathlib's C_7.
-- The Z_7 action is the restriction of the Q_7 action along its inclusion.
noncomputable local instance hardC7Z7Algebra : Algebra ℤ_[7] ℂ_[7] :=
  Algebra.compHom ℂ_[7] (algebraMap ℤ_[7] ℚ_[7])

local instance hardC7BoundedSMul : IsBoundedSMul ℤ_[7] ℂ_[7] := by
  apply IsBoundedSMul.of_norm_smul_le
  intro a b
  rw [Algebra.smul_def,norm_mul]
  change ‖algebraMap ℚ_[7] ℂ_[7] (a:ℚ_[7])‖ * ‖b‖ ≤ ‖a‖ * ‖b‖
  rw [norm_algebraMap',← PadicInt.norm_def]

theorem hard_C7_exists_i : ∃ i : ℂ_[7], i^2 = -1 :=
  IsAlgClosed.exists_pow_nat_eq (-1:ℂ_[7]) (by decide)

-- Pin both scalar-action instances explicitly; C7 is an abbreviation
-- of a completion and instance search can otherwise choose another path.
noncomputable def hardC7F (i : ℂ_[7]) (α : ℤ_[7]) : ℂ_[7] :=
  @hardMahlerF ℂ_[7] inferInstance inferInstance hardC7Z7Algebra hardC7BoundedSMul i α

-- Abstract the statement over the field BEFORE specializing. Keeping the
-- exact same proposition head in the theorem type and proof avoids expanding
-- the completion's algebraic and metric instance diamonds in kernel conversion.
def HardRationalZeroProperty
    (L : Type*) [NormedField L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L] : Prop :=
  ∀ i : L, i^2 = -1 →
    ((∃ α : ℤ_[7], hardMahlerF i α=0 ∧ ∃ q : ℚ, (q:ℚ_[7])=(α:ℚ_[7])) ↔
      ∃ n : ℕ, GlobalSeparation.hard n=0)

theorem hard_rational_zero_property
    (L : Type*) [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] :
    HardRationalZeroProperty L := by
  intro i hi
  exact hard_rational_zero_exists_iff i hi

theorem hard_C7_rational_zero_exists_iff :
    @HardRationalZeroProperty ℂ_[7] inferInstance inferInstance
      hardC7Z7Algebra hardC7BoundedSMul :=
  @hard_rational_zero_property ℂ_[7] inferInstance inferInstance inferInstance
    hardC7Z7Algebra hardC7BoundedSMul inferInstance inferInstance inferInstance


noncomputable def hardPadicEmbed
    {L : Type*} [NormedField L] [NormedAlgebra ℚ_[7] L] : ℤ_[7] →+* L :=
  (algebraMap ℚ_[7] L).comp (algebraMap ℤ_[7] ℚ_[7])

theorem hard_embed_norm {L : Type*} [NormedField L] [NormedAlgebra ℚ_[7] L]
    (x : ℤ_[7]) : ‖(hardPadicEmbed x : L)‖ = ‖x‖ := by
  change ‖algebraMap ℚ_[7] L (x:ℚ_[7])‖ = ‖x‖
  rw [norm_algebraMap',← PadicInt.norm_def]

theorem hard_embed_isometry {L : Type*} [NormedField L] [NormedAlgebra ℚ_[7] L] :
    Isometry (hardPadicEmbed : ℤ_[7] → L) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,hard_embed_norm]

-- This map has the same zeros as the Mahler function after subtracting
-- the input. Its exponential part is 1/7-Lipschitz.
noncomputable def hardTValue
    {L : Type*} [NormedField L] [Algebra ℤ_[7] L]
    [IsBoundedSMul ℤ_[7] L] (i : L) (x : ℤ_[7]) : L :=
  -((4:L)+hardExpPart i x)/48

theorem hard_F_factor
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    (i : L) (x : ℤ_[7]) :
    hardMahlerF i x = 48*(hardPadicEmbed x-hardTValue i x) := by
  unfold hardMahlerF hardTValue hardExpPart
  change algebraMap ℚ_[7] L (4+48*(x:ℚ_[7])) + _ =
    48*(algebraMap ℚ_[7] L (x:ℚ_[7])- _)
  simp only [map_add,map_mul,map_ofNat]
  field_simp <;> ring

theorem hard_T_value_lipschitz
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (x y : ℤ_[7]) :
    ‖hardTValue i x-hardTValue i y‖ ≤ (1/7:ℝ)*‖x-y‖ := by
  unfold hardTValue
  rw [show -(4+hardExpPart i x)/48 - -(4+hardExpPart i y)/48 =
      -(hardExpPart i x-hardExpPart i y)/48 by ring,
      norm_div,norm_neg,hard_norm_fortyeight,div_one]
  exact hard_exp_part_lipschitz i hi x y

-- Show that T really maps Z_7 to itself, rather than merely into C_7.
-- Closedness plus density of natural numbers avoids assuming this.
theorem hard_T_range
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (x : ℤ_[7]) :
    hardTValue i x ∈ Set.range (hardPadicEmbed : ℤ_[7] → L) := by
  have hLip : LipschitzWith (1/7:ℝ≥0) (hardTValue i) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro a b
    simpa [dist_eq_norm] using hard_T_value_lipschitz i hi a b
  refine PadicInt.denseRange_natCast.induction_on x ?_ ?_
  · exact (hard_embed_isometry (L:=L)).isClosedEmbedding.isClosed_range.preimage hLip.continuous
  · intro k
    let δ : ℤ_[7] := (48:ℤ_[7]).inv
    have hδ : (48:ℤ_[7])*δ=1 :=
      PadicInt.mul_inv (PadicInt.norm_natCast_eq_one_iff.mpr (by decide))
    have hδ' : (hardPadicEmbed δ : L) = (48:L)⁻¹ := by
      have H := congrArg (hardPadicEmbed : ℤ_[7] →+* L) hδ
      rw [map_mul,map_ofNat,map_one] at H
      apply (mul_left_cancel₀ (by norm_num : (48:L) ≠ 0))
      rw [H,mul_inv_cancel₀ (by norm_num : (48:L) ≠ 0)]
    refine ⟨(k:ℤ_[7])-δ*(GlobalSeparation.hard (4+48*k):ℤ_[7]),?_⟩
    have H := hard_F_factor i (k:ℤ_[7])
    rw [hard_mahler_nat_eq_original i hi,map_natCast] at H
    rw [map_sub,map_mul,hδ',map_natCast,map_intCast]
    apply (mul_left_cancel₀ (by norm_num : (48:L) ≠ 0))
    rw [mul_sub,← mul_assoc,mul_inv_cancel₀ (by norm_num : (48:L) ≠ 0),one_mul]
    linear_combination -H

noncomputable def hardT
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (x : ℤ_[7]) : ℤ_[7] :=
  Classical.choose (hard_T_range i hi x)

theorem hard_T_spec
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (x : ℤ_[7]) :
    hardPadicEmbed (hardT i hi x) = hardTValue i x :=
  Classical.choose_spec (hard_T_range i hi x)

theorem hard_T_contracting
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) :
    ContractingWith (1/7:ℝ≥0) (hardT i hi) := by
  refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro x y
  rw [← (hard_embed_isometry (L:=L)).dist_eq (hardT i hi x) (hardT i hi y)]
  rw [hard_T_spec,hard_T_spec]
  simpa [dist_eq_norm] using hard_T_value_lipschitz i hi x y

theorem hard_zero_iff_fixed
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (x : ℤ_[7]) :
    hardMahlerF i x=0 ↔ Function.IsFixedPt (hardT i hi) x := by
  rw [hard_F_factor i x,← hard_T_spec i hi x]
  have h48 : (48:L) ≠ 0 := by norm_num
  constructor
  · intro H
    have he := sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_left h48)
    exact ((hard_embed_isometry (L:=L)).injective he).symm
  · intro H
    change hardT i hi x=x at H
    rw [H,sub_self,mul_zero]

-- Existence and uniqueness are now consequences of completeness of Z_7.
theorem hard_mahler_exists_unique_zero
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) : ∃! α : ℤ_[7], hardMahlerF i α=0 := by
  let hc := hard_T_contracting i hi
  refine ⟨hc.fixedPoint, (hard_zero_iff_fixed i hi _).mpr hc.fixedPoint_isFixedPt,?_⟩
  intro b hb
  exact hc.fixedPoint_unique ((hard_zero_iff_fixed i hi b).mp hb)

-- At the unique root, irrationality is precisely the remaining Skolem
-- question. This is an equivalence, NOT a proof of irrationality.
theorem hard_unique_zero_irrational_iff
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7]) (hα : hardMahlerF i α=0) :
    (¬ ∃ q : ℚ, (q:ℚ_[7])=(α:ℚ_[7])) ↔
      ∀ n : ℕ, GlobalSeparation.hard n ≠ 0 := by
  obtain ⟨a,ha,hu⟩ := hard_mahler_exists_unique_zero i hi
  constructor
  · intro hir n hn
    obtain ⟨b,hb,q,hq⟩ := (hard_rational_zero_exists_iff i hi).mpr ⟨n,hn⟩
    have he : b=α := (hu b hb).trans (hu α hα).symm
    exact hir ⟨q,by rwa [← he]⟩
  · intro hn hq
    obtain ⟨n,hz⟩ := (hard_rational_zero_exists_iff i hi).mp ⟨α,hα,hq⟩
    exact hn n hz

-- Resume the original joint-orbit route at a rational zero. This explicit
-- termwise bridge shows that no nontrivial cyclotomic twist remains in
-- the positive integer branch. The orbital target is not yet excluded.
theorem hard_rational_root_orbital_target
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7])
    (hz : hardMahlerF i α=0)
    (hr : ∃ q : ℚ, (q:ℚ_[7])=(α:ℚ_[7])) :
    ∃ k : ℕ, α=(k:ℤ_[7]) ∧ (4+48*k)%336=100 ∧
      (∀ j : Fin 4,
        (hardLambda i j)^4 * principalInterp ((hardLambda i j)^48) α =
          (hardLambda i j)^(4+48*k)) ∧
      (GlobalSeparation.mul
        (GlobalSeparation.den (GlobalSeparation.gp GlobalSeparation.U (4+48*k)))
        (GlobalSeparation.gp GlobalSeparation.V (4+48*k))).re =
          -((2+24*k:ℕ):ℤ) := by
  obtain ⟨k,hα,hn,hgate⟩ :=
    (hard_mahler_rational_zero_iff i hi α).mp ⟨hz,hr⟩
  refine ⟨k,hα,hgate,?_,?_⟩
  · intro j
    rw [hα, principalInterp_nat _ (hard_principal_unit_norm i hi j) k,
      ← pow_mul, ← pow_add]
  · have H := GlobalSeparation.hard_even (2+24*k)
    have E : 2*(2+24*k)=4+48*k := by omega
    rw [E,hn] at H
    omega

-- These definitions are transparent propositions, not assumptions. All
-- algebraic/normed-field reductions are checked with a generic field.
def HardUniqueZeroProperty
    (L : Type*) [NormedField L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L] : Prop :=
  ∀ i : L, i^2 = -1 → ∃! α : ℤ_[7], hardMahlerF i α=0

theorem hard_unique_zero_property
    (L : Type*) [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L] :
    HardUniqueZeroProperty L := by
  intro i hi
  exact hard_mahler_exists_unique_zero i hi

def HardConcreteReductionProperty
    (L : Type*) [NormedField L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L] : Prop :=
  ∃ i : L, i^2 = -1 ∧
    ∃ α : ℤ_[7], hardMahlerF i α=0 ∧
      (∀ β : ℤ_[7], hardMahlerF i β=0 → β=α) ∧
      ((¬ ∃ q : ℚ, (q:ℚ_[7])=(α:ℚ_[7])) ↔
        ∀ n : ℕ, GlobalSeparation.hard n ≠ 0)

theorem hard_concrete_reduction_property
    (L : Type*) [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] :
    HardConcreteReductionProperty L := by
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:L) (by decide : 0 < (2:ℕ))
  obtain ⟨α,hα,hu⟩ := hard_mahler_exists_unique_zero i hi
  exact ⟨i,hi,α,hα,hu,hard_unique_zero_irrational_iff i hi α hα⟩

-- The two concrete statements use exactly the same predicate heads as
-- the generic proofs. No additional mathematical hypotheses are supplied.
theorem hard_C7_exists_unique_zero :
    @HardUniqueZeroProperty ℂ_[7] inferInstance inferInstance
      hardC7Z7Algebra hardC7BoundedSMul :=
  @hard_unique_zero_property ℂ_[7] inferInstance inferInstance inferInstance
    hardC7Z7Algebra hardC7BoundedSMul inferInstance inferInstance

theorem hard_C7_concrete_reduction :
    @HardConcreteReductionProperty ℂ_[7] inferInstance inferInstance
      hardC7Z7Algebra hardC7BoundedSMul :=
  @hard_concrete_reduction_property ℂ_[7] inferInstance inferInstance inferInstance
    hardC7Z7Algebra hardC7BoundedSMul inferInstance inferInstance inferInstance

end DOAMGalois
#print axioms DOAMGalois.hard_ultra_sum_le
#print axioms DOAMGalois.hard_norm_seven
#print axioms DOAMGalois.hard_norm_fortyeight
#print axioms DOAMGalois.hard_principal_unit_le_seventh
#print axioms DOAMGalois.hard_principal_pow_seven
#print axioms DOAMGalois.hard_principal_pow_seven_iter
#print axioms DOAMGalois.hard_interp_lipschitz_zero
#print axioms DOAMGalois.hard_interp_lipschitz
#print axioms DOAMGalois.hard_exp_part_lipschitz
#print axioms DOAMGalois.hard_C7_exists_i
#print axioms DOAMGalois.hard_rational_zero_property
#print axioms DOAMGalois.hard_C7_rational_zero_exists_iff
#print axioms DOAMGalois.hard_embed_norm
#print axioms DOAMGalois.hard_embed_isometry
#print axioms DOAMGalois.hard_F_factor
#print axioms DOAMGalois.hard_T_value_lipschitz
#print axioms DOAMGalois.hard_T_range
#print axioms DOAMGalois.hard_T_spec
#print axioms DOAMGalois.hard_T_contracting
#print axioms DOAMGalois.hard_zero_iff_fixed
#print axioms DOAMGalois.hard_mahler_exists_unique_zero
#print axioms DOAMGalois.hard_unique_zero_irrational_iff
#print axioms DOAMGalois.hard_unique_zero_property
#print axioms DOAMGalois.hard_concrete_reduction_property
#print axioms DOAMGalois.hard_C7_exists_unique_zero
#print axioms DOAMGalois.hard_C7_concrete_reduction

#print axioms DOAMGalois.hard_rational_root_orbital_target


namespace DOAMGalois

-- Shared precision for the exact proposed radices and the minimal example.
theorem shared_radix_valuation (p q : ℕ)
    (hp : p=5 ∨ p=7 ∨ p=13)
    (hq : q=455 ∨ q=12^12-1 ∨ q=60*(60^12-1)) :
    padicValNat p q=1 := by
  have hp' : p.Prime := by
    rcases hp with rfl|rfl|rfl <;> decide
  letI : Fact p.Prime := ⟨hp'⟩
  have hq0 : q≠0 := by
    rcases hq with rfl|rfl|rfl <;> decide
  have hd : p^1 ∣ q := by
    rcases hp with rfl|rfl|rfl <;>
      rcases hq with rfl|rfl|rfl <;> decide
  have hn : ¬ p^2 ∣ q := by
    rcases hp with rfl|rfl|rfl <;>
      rcases hq with rfl|rfl|rfl <;> decide
  have L := (padicValNat_dvd_iff_le hq0).mp hd
  have H : ¬ 2≤padicValNat p q := by
    intro h
    exact hn ((padicValNat_dvd_iff_le hq0).mpr h)
  omega

-- Integer exponents include the inverse direction. This synchronizes
-- valuations of the rational scale, not the roots of different interpolations.
theorem shared_radix_signed_precision (p q : ℕ) (k : ℤ)
    (hp : p=5 ∨ p=7 ∨ p=13)
    (hq : q=455 ∨ q=12^12-1 ∨ q=60*(60^12-1)) :
    padicValRat p ((q:ℚ)^k)=k := by
  have hp' : p.Prime := by
    rcases hp with rfl|rfl|rfl <;> decide
  letI : Fact p.Prime := ⟨hp'⟩
  have h : padicValRat p (q:ℚ)=1 := by
    rw [padicValRat.of_nat, shared_radix_valuation p q hp hq]
    rfl
  rw [padicValRat.zpow,h,mul_one]

end DOAMGalois
#print axioms DOAMGalois.shared_radix_valuation
#print axioms DOAMGalois.shared_radix_signed_precision


namespace DOAMGalois

-- Zero is stated by equality, since padicValRat takes values in Z and
-- uses a special convention at zero, not the extended valuation infinity.
-- This countermodel concerns the valuation profile ALONE, not the
-- actual analytic roots. All three components use the same scale.
theorem normalized_contact_profile_compatible (q n : ℕ)
    (hq : q=455 ∨ q=12^12-1 ∨ q=60*(60^12-1)) :
    ∃ e5 e7 e13 : ℚ,
      e5≠0 ∧ e7=0 ∧ e13≠0 ∧
      padicValRat 5 e5=(n:ℤ)+1 ∧ padicValRat 13 e13=(n:ℤ) ∧
      padicValRat 5 (e5/(q:ℚ)^n)=1 ∧
      e7/(q:ℚ)^n=0 ∧ padicValRat 13 (e13/(q:ℚ)^n)=0 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hq0 : q≠0 := by
    rcases hq with rfl|rfl|rfl <;> decide
  have hQ : (q:ℚ)^n≠0 := pow_ne_zero _ (by exact_mod_cast hq0)
  have v5 : padicValRat 5 ((q:ℚ)^n)=(n:ℤ) := by
    simpa only [zpow_natCast] using
      shared_radix_signed_precision 5 q (n:ℤ) (Or.inl rfl) hq
  have v13 : padicValRat 13 ((q:ℚ)^n)=(n:ℤ) := by
    simpa only [zpow_natCast] using
      shared_radix_signed_precision 13 q (n:ℤ) (Or.inr (Or.inr rfl)) hq
  have h5 : padicValRat 5 (5:ℚ)=1 := by
    exact padicValRat.self (by decide)
  refine ⟨5*(q:ℚ)^n,0,(q:ℚ)^n,mul_ne_zero (by norm_num) hQ,rfl,hQ,?_,v13,?_,by simp,?_⟩
  · rw [padicValRat.mul (by norm_num) hQ,h5,v5]
    omega
  · rw [show (5*(q:ℚ)^n)/(q:ℚ)^n=5 by field_simp]
    exact h5
  · rw [div_self hQ]
    simp

open GlobalSeparation

-- Test the proposed moving-center reflection on the ACTUAL powers.
-- The two axes group the same four terms differently.
def normalizedReflectionPair (k : ℕ) (swap : Bool) : G :=
  if swap then
    mul (gp U (2*k)) (GlobalSeparation.conj (den (GlobalSeparation.conj (gp V (2*k)))))
  else mul (den (gp U (2*k))) (gp V (2*k))

-- After normalization, point reflection about -k/Q^(2k) and
-- complex conjugation agree precisely when the original readout is 0.
-- Imaginary components agree identically. This is a tested equivalence,
-- not a proof of the open implication to a split-prime zero.
theorem normalized_moving_center_reflection (k q : ℕ) (swap : Bool)
    (hq : q≠0) :
    let x : ℚ := ((normalizedReflectionPair k swap).re:ℚ)/(q:ℚ)^(2*k)
    let c : ℚ := -(k:ℚ)/(q:ℚ)^(2*k)
    2*c-x=x ↔ hard (2*k)=0 := by
  have hread : hard (2*k)=2*(k:ℤ)+2*(normalizedReflectionPair k swap).re := by
    rw [hard_even]
    cases swap <;> simp [normalizedReflectionPair,mul,GlobalSeparation.conj,den,add] <;> grind
  have hQ : (q:ℚ)^(2*k)≠0 := pow_ne_zero _ (by exact_mod_cast hq)
  have hc : (hard (2*k):ℚ)=2*(k:ℚ)+2*((normalizedReflectionPair k swap).re:ℚ) := by
    exact_mod_cast hread
  dsimp only
  constructor
  · intro h
    field_simp [hQ] at h
    have H : (hard (2*k):ℚ)=0 := by linarith
    exact_mod_cast H
  · intro h
    have H : (hard (2*k):ℚ)=0 := by exact_mod_cast h
    field_simp [hQ]
    linarith

end DOAMGalois
#print axioms DOAMGalois.normalized_contact_profile_compatible
#print axioms DOAMGalois.normalized_moving_center_reflection


namespace DOAMGalois
open GlobalSeparation

-- A discrete bridge using the actual Gaussian unit part, not an arbitrary
-- contact profile. No rationality or separation hypothesis is inserted.
def contactW13 (k : ℕ) : G :=
  mul (den (gp U (2*k))) (gp V (2*k))

def contactS13 (k : ℕ) : G :=
  GlobalSeparation.add ⟨2*(k:ℤ),0⟩ (GlobalSeparation.conj (contactW13 k))

theorem contact13_norm_identity (k : ℕ) :
    GlobalSeparation.norm (contactS13 k) =
      2*(k:ℤ)*hard (2*k) + GlobalSeparation.norm (contactW13 k) := by
  have H := hard_even k
  change hard (2*k)=2*(k:ℤ)+2*(contactW13 k).re at H
  rw [H]
  simp only [contactS13,GlobalSeparation.norm,GlobalSeparation.conj,GlobalSeparation.add]
  ring

theorem contact13_W_norm (k : ℕ) :
    GlobalSeparation.norm (contactW13 k) =
      GlobalSeparation.norm (den (gp U (2*k)))*(13:ℤ)^(2*k) := by
  unfold contactW13
  rw [norm_mul,norm_gp]
  rw [show GlobalSeparation.norm V=(13:ℤ) by decide]

theorem contact13_W_bounds (k : ℕ) :
    841*(65:ℤ)^(2*k) ≤ GlobalSeparation.norm (contactW13 k) ∧
    GlobalSeparation.norm (contactW13 k) ≤ 1521*(65:ℤ)^(2*k) := by
  have ha : GlobalSeparation.norm (gp U (2*k))=(5:ℤ)^(2*k) := by
    rw [norm_gp,show GlobalSeparation.norm U=(5:ℤ) by decide]
  have h13 : 0≤(13:ℤ)^(2*k) := by positivity
  have lo := mul_le_mul_of_nonneg_right (norm_den_lower (gp U (2*k))) h13
  have hi := mul_le_mul_of_nonneg_right (norm_den_upper (gp U (2*k))) h13
  rw [ha] at lo hi
  rw [contact13_W_norm]
  have E : (5:ℤ)^(2*k)*(13:ℤ)^(2*k)=(65:ℤ)^(2*k) := by
    rw [← mul_pow]
    norm_num
  constructor <;> nlinarith only [lo,hi,E]

-- The factor n in the norm identity is absorbed by the same
-- exponential margin; 26 is a deliberately conservative half-index.
theorem contact13_arch_margin (k : ℕ) (hk : 26≤k) :
    -(13:ℤ)^(2*k) < 2*(k:ℤ)*hard (2*k) ∧
    2*(k:ℤ)*hard (2*k) < (13:ℤ)^(2*k) := by
  let R : ℤ := (65:ℤ)^k
  let x : ℤ := (contactW13 k).re
  let y : ℤ := (contactW13 k).im
  have hR : 0<R := by dsimp [R]; positivity
  have H := (contact13_W_bounds k).2
  rw [show (65:ℤ)^(2*k)=R*R by dsimp [R]; rw [show 2*k=k+k by omega,pow_add]] at H
  change x*x+y*y≤1521*(R*R) at H
  have hxhi : x≤39*R := by
    by_contra h
    have P := mul_pos (show 0<x-39*R by omega) (show 0<x+39*R by omega)
    nlinarith only [P,H,GlobalSeparation.sq_nonneg y]
  have hxlo : -39*R≤x := by
    by_contra h
    have P := mul_pos (show 0< -x-39*R by omega) (show 0< -x+39*R by omega)
    nlinarith only [P,H,GlobalSeparation.sq_nonneg y]
  have hkr : (k:ℤ)≤R := by
    dsimp [R]
    exact_mod_cast (Nat.le_of_lt (nat_lt_pow65 k))
  have hk0 : 0≤(k:ℤ) := by positivity
  have hread := hard_even k
  change hard (2*k)=2*(k:ℤ)+2*x at hread
  have hlow : -(80*R)≤hard (2*k) := by linarith
  have hhigh : hard (2*k)≤80*R := by linarith
  have L := mul_le_mul_of_nonneg_left hlow (show 0≤2*(k:ℤ) by positivity)
  have U' := mul_le_mul_of_nonneg_left hhigh (show 0≤2*(k:ℤ) by positivity)
  have hk2 : (k:ℤ)≤(2:ℤ)^k := by
    exact_mod_cast (Nat.le_of_lt (nat_lt_pow2 k))
  have hM : 2*(k:ℤ)*(80*R)≤160*(130:ℤ)^k := by
    calc
      _ = (k:ℤ)*(160*R) := by ring
      _ ≤ (2:ℤ)^k*(160*R) := mul_le_mul_of_nonneg_right hk2 (by positivity)
      _ = _ := by dsimp [R]; rw [show (130:ℤ)=2*65 by norm_num,mul_pow]; ring
  have hg : 160*(130:ℤ)^k < (169:ℤ)^k := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, k=26+j := ⟨k-26,by omega⟩
    rw [hj]
    clear hj
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [show 26+(j+1)=26+j+1 by omega,pow_succ,pow_succ]
      have hpos : 0<(130:ℤ)^(26+j) := by positivity
      have P := mul_lt_mul_of_pos_right ih (show (0:ℤ)<169 by norm_num)
      nlinarith only [P,hpos]
  have he : (169:ℤ)^k=(13:ℤ)^(2*k) := by
    rw [show (169:ℤ)=13^2 by norm_num,← pow_mul]
  rw [he] at hg
  constructor <;> nlinarith only [L,U',hM,hg]

-- Exact finite certificate: divisibility of the norm by 13^n is
-- equivalent to zero of the original recurrence, for every even n>=52.
theorem contact13_norm_dvd_iff (k : ℕ) (hk : 26≤k) :
    (13:ℤ)^(2*k) ∣ GlobalSeparation.norm (contactS13 k) ↔ hard (2*k)=0 := by
  let D : ℤ := (13:ℤ)^(2*k)
  have hD : 0<D := by dsimp [D]; positivity
  have hW : D ∣ GlobalSeparation.norm (contactW13 k) := by
    refine ⟨GlobalSeparation.norm (den (gp U (2*k))),?_⟩
    rw [contact13_W_norm]
    dsimp [D]
    ring
  change D ∣ GlobalSeparation.norm (contactS13 k) ↔ _
  constructor
  · intro h
    have he := dvd_sub h hW
    rw [contact13_norm_identity] at he
    have hprod : D ∣ 2*(k:ℤ)*hard (2*k) := by
      simpa only [add_sub_cancel_right] using he
    obtain ⟨t,ht⟩ := hprod
    obtain ⟨hl,hu⟩ := contact13_arch_margin k hk
    change -D<2*(k:ℤ)*hard (2*k) at hl
    change 2*(k:ℤ)*hard (2*k)<D at hu
    rw [ht] at hl hu
    have ht0 : t=0 := by
      by_contra h
      rcases lt_or_gt_of_ne h with hneg|hpos
      · have P := mul_nonneg hD.le (show 0≤ -t-1 by omega)
        nlinarith only [P,hl]
      · have P := mul_nonneg hD.le (show 0≤t-1 by omega)
        nlinarith only [P,hu]
    rw [ht0,mul_zero] at ht
    have hk' : (k:ℤ)≠0 := by omega
    exact (mul_eq_zero.mp ht).resolve_left (mul_ne_zero (by norm_num) hk')
  · intro hz
    rw [contact13_norm_identity,hz,mul_zero,zero_add]
    exact hW

theorem contact13_norm_ne_zero (k : ℕ) (hk : 26≤k) :
    GlobalSeparation.norm (contactS13 k)≠0 := by
  intro h
  have hz := (contact13_norm_dvd_iff k hk).mp (by rw [h]; exact dvd_zero _)
  have H := contact13_norm_identity k
  rw [h,hz,mul_zero,zero_add] at H
  have L := (contact13_W_bounds k).1
  have P : 0<841*(65:ℤ)^(2*k) := by positivity
  linarith

theorem contact13_finite_norm_iff (k : ℕ) (hk : 26≤k) :
    padicValInt 13 (GlobalSeparation.norm (contactS13 k)) < 2*k ↔
      hard (2*k)≠0 := by
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have H := padicValInt_dvd_iff (p:=13) (2*k) (GlobalSeparation.norm (contactS13 k))
  have hz := contact13_norm_ne_zero k hk
  rw [or_iff_right hz] at H
  have E := (contact13_norm_dvd_iff k hk).symm.trans H
  simpa only [not_le] using (not_congr E).symm

-- Use the already verified full 7-adic interpolation. An infinite
-- valuation is encoded as equality of the index to its unique root.
-- This closes the DISCRETE norm-to-root bridge, not the independent
-- analytic construction of the split-prime roots gamma5 and gamma13.
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem contact13_iff_exact7
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7])
    (hα : hardMahlerF i α=0) (j : ℕ) (hj : 1≤j) :
    (13:ℤ)^(4+48*j) ∣ GlobalSeparation.norm (contactS13 (2+24*j)) ↔
      α=(j:ℤ_[7]) := by
  have hk : 26≤2+24*j := by omega
  have E : 2*(2+24*j)=4+48*j := by omega
  have H := contact13_norm_dvd_iff (2+24*j) hk
  rw [E] at H
  obtain ⟨a,ha,hu⟩ := hard_mahler_exists_unique_zero i hi
  constructor
  · intro h
    have hz := (hard_mahler_nat_zero_iff i hi j).mpr (H.mp h)
    exact (hu α hα).trans (hu (j:ℤ_[7]) hz).symm
  · intro h
    apply H.mpr
    apply (hard_mahler_nat_zero_iff i hi j).mp
    rwa [← h]

theorem contact13_finite_iff_nonintegral7
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7])
    (hα : hardMahlerF i α=0) (j : ℕ) (hj : 1≤j) :
    padicValInt 13 (GlobalSeparation.norm (contactS13 (2+24*j))) < 4+48*j ↔
      α≠(j:ℤ_[7]) := by
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hk : 26≤2+24*j := by omega
  have E : 2*(2+24*j)=4+48*j := by omega
  have H := padicValInt_dvd_iff (p:=13) (4+48*j)
    (GlobalSeparation.norm (contactS13 (2+24*j)))
  rw [or_iff_right (contact13_norm_ne_zero _ hk)] at H
  have C := (contact13_iff_exact7 i hi α hα j hj).symm.trans H
  simpa only [not_le] using (not_congr C).symm

-- The only remaining inequality is explicitly a proposition, not an axiom.
-- The finite exceptional index j=0 is checked at the actual initial term.
theorem hard_nonzero_iff_discrete_contact13 :
    (∀ n : ℕ, hard n≠0) ↔
      ∀ j : ℕ, 1≤j →
        padicValInt 13 (GlobalSeparation.norm (contactS13 (2+24*j))) < 4+48*j := by
  constructor
  · intro h j hj
    have H := (contact13_finite_norm_iff (2+24*j) (by omega)).mpr (h _)
    simpa only [show 2*(2+24*j)=4+48*j by omega] using H
  · intro h n hz
    have hg := hard_ordinary_zero_mod48 n hz
    let j := n/48
    have hn : n=4+48*j := by dsimp [j]; omega
    by_cases hj : j=0
    · have h4 : hard 4≠0 := by decide
      apply h4
      simpa [hn,hj] using hz
    · have H := (contact13_finite_norm_iff (2+24*j) (by omega)).mp
        (by simpa only [show 2*(2+24*j)=4+48*j by omega] using h j (by omega))
      apply H
      rwa [show 2*(2+24*j)=n by omega]

end DOAMGalois
#print axioms DOAMGalois.contact13_norm_identity
#print axioms DOAMGalois.contact13_W_norm
#print axioms DOAMGalois.contact13_W_bounds
#print axioms DOAMGalois.contact13_arch_margin
#print axioms DOAMGalois.contact13_norm_dvd_iff
#print axioms DOAMGalois.contact13_norm_ne_zero
#print axioms DOAMGalois.contact13_finite_norm_iff
#print axioms DOAMGalois.contact13_iff_exact7
#print axioms DOAMGalois.contact13_finite_iff_nonintegral7
#print axioms DOAMGalois.hard_nonzero_iff_discrete_contact13


namespace DOAMGalois
open GlobalSeparation

-- Exact exponential-polynomial form of the integer norm sequence.
-- The extra roots arise from the cross term in the Gaussian norm.
theorem contact13_norm_lrs_form (k : ℕ) :
    GlobalSeparation.norm (contactS13 k) =
      2*(k:ℤ)*hard (2*k) + 1173*(65:ℤ)^(2*k) +
        68*(mul ⟨4,1⟩ (gp ⟨39,-52⟩ (2*k))).re := by
  have hden (a : G) : GlobalSeparation.norm (den a) =
      1173*GlobalSeparation.norm a + 68*(mul ⟨4,1⟩ (mul a a)).re := by
    simp only [GlobalSeparation.norm,den,GlobalSeparation.add,
      GlobalSeparation.mul,GlobalSeparation.conj]
    ring
  have hp (n : ℕ) : gp ⟨13,0⟩ n = ⟨(13:ℤ)^n,0⟩ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [gp,ih,pow_succ]
      apply geq <;> simp [GlobalSeparation.mul]
  rw [contact13_norm_identity,contact13_W_norm,hden,norm_gp,
    show GlobalSeparation.norm U=(5:ℤ) by decide]
  rw [show (65:ℤ)^(2*k)=(5:ℤ)^(2*k)*(13:ℤ)^(2*k) by
    rw [← mul_pow]; norm_num]
  rw [show (⟨39,-52⟩:G)=mul ⟨13,0⟩ (mul U U) by decide,
    gp_product_g,gp_product_g,hp]
  simp only [GlobalSeparation.mul]
  ring

-- Bugeaud--Evertse Theorem 1.1 at epsilon=1/2 would yield the
-- explicit hypothesis hS eventually. This adapter does NOT formalize
-- or assume the Subspace Theorem as a new global axiom.
theorem contact13_from_half_Spart (k : ℕ) (hk : 26≤k)
    (hS : (13:ℤ)^(2*padicValInt 13 (GlobalSeparation.norm (contactS13 k))) ≤
      GlobalSeparation.norm (contactS13 k)) :
    hard (2*k)≠0 := by
  intro hz
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hv : 2*k≤padicValInt 13 (GlobalSeparation.norm (contactS13 k)) := by
    have H := (padicValInt_dvd_iff (p:=13) (2*k)
      (GlobalSeparation.norm (contactS13 k))).mp ((contact13_norm_dvd_iff k hk).mpr hz)
    exact H.resolve_left (contact13_norm_ne_zero k hk)
  have hP : (13:ℤ)^(2*(2*k)) ≤
      (13:ℤ)^(2*padicValInt 13 (GlobalSeparation.norm (contactS13 k))) := by
    gcongr <;> norm_num
  have hm (n : ℕ) (hn : 52≤n) :
      1521*(65:ℤ)^n < (169:ℤ)^n := by
    obtain ⟨j,hj⟩ : ∃ j : ℕ, n=52+j := ⟨n-52,by omega⟩
    subst n
    clear hn
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [show 52+(j+1)=52+j+1 by omega,pow_succ,pow_succ]
      have hp : 0<(65:ℤ)^(52+j) := by positivity
      have P := mul_lt_mul_of_pos_right ih (show (0:ℤ)<169 by norm_num)
      nlinarith only [P,hp]
  have H := hm (2*k) (by omega)
  rw [show (169:ℤ)=13^2 by norm_num,← pow_mul] at H
  have hW := (contact13_W_bounds k).2
  have hN : GlobalSeparation.norm (contactS13 k) =
      GlobalSeparation.norm (contactW13 k) := by
    rw [contact13_norm_identity,hz,mul_zero,zero_add]
  have hSW : GlobalSeparation.norm (contactS13 k) ≤ 1521*(65:ℤ)^(2*k) :=
    hN.le.trans hW
  exact (not_lt_of_ge (hP.trans (hS.trans hSW))) H

end DOAMGalois
#print axioms DOAMGalois.contact13_norm_lrs_form
#print axioms DOAMGalois.contact13_from_half_Spart


namespace DOAMGalois
open GlobalSeparation

-- Test the small-height matching step of Bajpai--Bennett on the
-- actual cross-pair groupings. All n=4 mod240 are covered; no zero
-- hypothesis or S-unit theorem is used in these arithmetic facts.
theorem match_phase_mod (p : ℤ) (a : G) (r L j : ℕ)
    (h : DOAMFinitePrefix.modG p (gp a (r+L)) =
      DOAMFinitePrefix.modG p (gp a r)) :
    DOAMFinitePrefix.modG p (gp a (r+L*j)) =
      DOAMFinitePrefix.modG p (gp a r) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,DOAMFinitePrefix.gp_add]
    calc
      _ = DOAMFinitePrefix.modG p
          (mul (DOAMFinitePrefix.modG p (gp a (r+L*j))) (gp a L)) :=
        (DOAMFinitePrefix.modG_mul p _ _).symm
      _ = DOAMFinitePrefix.modG p
          (mul (DOAMFinitePrefix.modG p (gp a r)) (gp a L)) := by rw [ih]
      _ = _ := by
        rw [DOAMFinitePrefix.modG_mul,← DOAMFinitePrefix.gp_add]
        exact h

theorem match_den_norm_mod (p : ℤ) (a b : G)
    (h : DOAMFinitePrefix.modG p a=DOAMFinitePrefix.modG p b) :
    GlobalSeparation.norm (den a)%p=GlobalSeparation.norm (den b)%p := by
  have hr := congrArg G.re h
  have hi := congrArg G.im h
  change a.re%p=b.re%p at hr
  change a.im%p=b.im%p at hi
  obtain ⟨x,hx⟩ := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hr)
  obtain ⟨y,hy⟩ := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hi)
  have ex : a.re=b.re+p*x := by omega
  have ey : a.im=b.im+p*y := by omega
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨2*(38*b.re-b.im)*(38*x-y)+2*(30*b.im-b.re)*(30*y-x)
    +p*((38*x-y)^2+(30*y-x)^2),?_⟩
  simp only [GlobalSeparation.norm,den,GlobalSeparation.add,
    GlobalSeparation.mul,GlobalSeparation.conj]
  rw [ex,ey]
  ring

-- Removing all 5/13 factors leaves exponentially large norm
-- cofactors in both ways of matching different conjugate pairs.
theorem match_cross_cofactors (j : ℕ) :
    let n := 4+240*j
    let a := GlobalSeparation.norm (den (gp U n))
    let b := GlobalSeparation.norm (den (gp ⟨3,-2⟩ n))/5
    a%325=133 ∧ b%65=38 ∧
      5*b=GlobalSeparation.norm (den (gp ⟨3,-2⟩ n)) ∧
      841*(5:ℤ)^n≤a ∧ 841*(13:ℤ)^n≤5*b := by
  let n := 4+240*j
  let a := GlobalSeparation.norm (den (gp U n))
  let d := GlobalSeparation.norm (den (gp ⟨3,-2⟩ n))
  let b := d/5
  change a%325=133 ∧ b%65=38 ∧ 5*b=d ∧
    841*(5:ℤ)^n≤a ∧ 841*(13:ℤ)^n≤5*b
  have hU : DOAMFinitePrefix.modG 325 (gp U (4+240)) =
      DOAMFinitePrefix.modG 325 (gp U 4) := by
    rw [← DOAMFinitePrefix.mgp_correct 325 U (4+240),
      ← DOAMFinitePrefix.mgp_correct 325 U 4]
    decide +kernel
  have hV : DOAMFinitePrefix.modG 325 (gp ⟨3,-2⟩ (4+240)) =
      DOAMFinitePrefix.modG 325 (gp ⟨3,-2⟩ 4) := by
    rw [← DOAMFinitePrefix.mgp_correct 325 ⟨3,-2⟩ (4+240),
      ← DOAMFinitePrefix.mgp_correct 325 ⟨3,-2⟩ 4]
    decide +kernel
  have ha : a%325=133 := by
    change GlobalSeparation.norm (den (gp U (4+240*j)))%325=133
    rw [match_den_norm_mod 325 _ _ (match_phase_mod 325 U 4 240 j hU)]
    decide
  have hd : d%325=190 := by
    change GlobalSeparation.norm (den (gp ⟨3,-2⟩ (4+240*j)))%325=190
    rw [match_den_norm_mod 325 _ _ (match_phase_mod 325 ⟨3,-2⟩ 4 240 j hV)]
    decide
  have hb : b%65=38 := by dsimp [b]; omega
  have he : 5*b=d := by dsimp [b]; omega
  have L := norm_den_lower (gp U n)
  rw [norm_gp,show GlobalSeparation.norm U=(5:ℤ) by decide] at L
  have M := norm_den_lower (gp ⟨3,-2⟩ n)
  rw [norm_gp,show GlobalSeparation.norm (⟨3,-2⟩:G)=(13:ℤ) by decide] at M
  refine ⟨ha,hb,he, L,?_⟩
  rw [he]
  exact M

end DOAMGalois
#print axioms DOAMGalois.match_phase_mod
#print axioms DOAMGalois.match_den_norm_mod
#print axioms DOAMGalois.match_cross_cofactors


namespace DOAMGalois
open GlobalSeparation

-- The remaining pairings: conjugate pairs and the linear term paired
-- with one of the exponentials. These residues are on the actual gate.
theorem match_shift_norm_mod (p t : ℤ) (z : G) :
    GlobalSeparation.norm (GlobalSeparation.add ⟨t,0⟩ z)%p =
    GlobalSeparation.norm
      (GlobalSeparation.add ⟨t%p,0⟩ (DOAMFinitePrefix.modG p z))%p := by
  let a := GlobalSeparation.add ⟨t,0⟩ z
  let b := GlobalSeparation.add ⟨t%p,0⟩ (DOAMFinitePrefix.modG p z)
  let x := t/p+z.re/p
  let y := z.im/p
  have hx : a.re=b.re+p*x := by
    dsimp [a,b,x,GlobalSeparation.add,DOAMFinitePrefix.modG]
    have h1 := Int.emod_add_mul_ediv t p
    have h2 := Int.emod_add_mul_ediv z.re p
    grind
  have hy : a.im=b.im+p*y := by
    dsimp [a,b,y,GlobalSeparation.add,DOAMFinitePrefix.modG]
    have h := Int.emod_add_mul_ediv z.im p
    grind
  change GlobalSeparation.norm a%p=GlobalSeparation.norm b%p
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  refine ⟨2*b.re*x+2*b.im*y+p*(x*x+y*y),?_⟩
  simp only [GlobalSeparation.norm,hx,hy]
  ring

theorem match_remaining_pair_residues (j : ℕ)
    (hn : (4+48*j)%65=19) :
    let n := 4+48*j
    let P := mul (gp ⟨8,1⟩ n) ⟨34,0⟩
    let Q := mul (gp ⟨-4,7⟩ n) ⟨4,1⟩
    (2*P.re)%65=24 ∧ (2*Q.re)%65=22 ∧
      GlobalSeparation.norm (GlobalSeparation.add ⟨(n:ℤ),0⟩ P)%65=37 ∧
      GlobalSeparation.norm (GlobalSeparation.add ⟨(n:ℤ),0⟩ Q)%65=64 := by
  let n := 4+48*j
  let P := mul (gp ⟨8,1⟩ n) ⟨34,0⟩
  let Q := mul (gp ⟨-4,7⟩ n) ⟨4,1⟩
  have ha0 : DOAMFinitePrefix.modG 65 (gp ⟨8,1⟩ (4+48)) =
      DOAMFinitePrefix.modG 65 (gp ⟨8,1⟩ 4) := by
    rw [← DOAMFinitePrefix.mgp_correct 65 ⟨8,1⟩ (4+48),
      ← DOAMFinitePrefix.mgp_correct 65 ⟨8,1⟩ 4]
    decide +kernel
  have hb0 : DOAMFinitePrefix.modG 65 (gp ⟨-4,7⟩ (4+48)) =
      DOAMFinitePrefix.modG 65 (gp ⟨-4,7⟩ 4) := by
    rw [← DOAMFinitePrefix.mgp_correct 65 ⟨-4,7⟩ (4+48),
      ← DOAMFinitePrefix.mgp_correct 65 ⟨-4,7⟩ 4]
    decide +kernel
  have hA : DOAMFinitePrefix.modG 65 (gp ⟨8,1⟩ n)=⟨8,1⟩ :=
    (match_phase_mod 65 ⟨8,1⟩ 4 48 j ha0).trans (by decide)
  have hB : DOAMFinitePrefix.modG 65 (gp ⟨-4,7⟩ n)=⟨33,56⟩ :=
    (match_phase_mod 65 ⟨-4,7⟩ 4 48 j hb0).trans (by decide)
  have hP : DOAMFinitePrefix.modG 65 P=⟨12,34⟩ := by
    dsimp [P]
    rw [← DOAMFinitePrefix.modG_mul,hA]
    decide
  have hQ : DOAMFinitePrefix.modG 65 Q=⟨11,62⟩ := by
    dsimp [Q]
    rw [← DOAMFinitePrefix.modG_mul,hB]
    decide
  have hp := congrArg G.re hP
  have hq := congrArg G.re hQ
  change P.re%65=12 at hp
  change Q.re%65=11 at hq
  have hn' : (n:ℤ)%65=19 := by
    change n%65=19 at hn
    exact_mod_cast hn
  change (2*P.re)%65=24 ∧ (2*Q.re)%65=22 ∧
    GlobalSeparation.norm (GlobalSeparation.add ⟨(n:ℤ),0⟩ P)%65=37 ∧
    GlobalSeparation.norm (GlobalSeparation.add ⟨(n:ℤ),0⟩ Q)%65=64
  refine ⟨?_,?_,?_,?_⟩
  · rw [Int.mul_emod,hp]
    decide
  · rw [Int.mul_emod,hq]
    decide
  · rw [match_shift_norm_mod,hn',hP]
    decide
  · rw [match_shift_norm_mod,hn',hQ]
    decide

end DOAMGalois
#print axioms DOAMGalois.match_shift_norm_mod
#print axioms DOAMGalois.match_remaining_pair_residues


namespace DOAMGalois
open GlobalSeparation

-- Bugeaud--Evertse, Mathematika 63 (2017), Theorem 1.1:
-- with delta=0, epsilon=3/5, its conclusion at a given index
-- implies hS. The inequality is written without real roots/logs.
-- This does not claim the external bound for all indices.
theorem literature_three_fifths_margin (n : ℕ) (hn : 73≤n) :
    (1521*(65:ℤ)^n)^3 < (13:ℤ)^(5*n) := by
  have H (j : ℕ) : (1521:ℤ)^3*(274625:ℤ)^(73+j) <
      (371293:ℤ)^(73+j) := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      rw [show 73+(j+1)=73+j+1 by omega]
      rw [pow_succ (274625:ℤ),pow_succ (371293:ℤ)]
      have hp : 0≤(1521:ℤ)^3*(274625:ℤ)^(73+j) := by positivity
      calc
        _ = ((1521:ℤ)^3*(274625:ℤ)^(73+j))*274625 := by ring
        _ ≤ ((1521:ℤ)^3*(274625:ℤ)^(73+j))*371293 :=
          mul_le_mul_of_nonneg_left (by norm_num) hp
        _ < _ := mul_lt_mul_of_pos_right ih (by norm_num)
  obtain ⟨j,hj⟩ : ∃ j : ℕ, n=73+j := ⟨n-73,by omega⟩
  have E := H j
  rw [← hj] at E
  rw [mul_pow,← pow_mul, Nat.mul_comm n 3, pow_mul, pow_mul]
  change (1521:ℤ)^3*(274625:ℤ)^n < (371293:ℤ)^n
  exact E

theorem literature_three_fifths_excludes_zero (k : ℕ) (hk : 37≤k)
    (hS : (13:ℤ)^(5*padicValInt 13 (GlobalSeparation.norm (contactS13 k))) ≤
      (GlobalSeparation.norm (contactS13 k))^3) :
    hard (2*k)≠0 := by
  intro hz
  letI : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hk26 : 26≤k := by omega
  have hv : 2*k≤padicValInt 13 (GlobalSeparation.norm (contactS13 k)) := by
    have H := (padicValInt_dvd_iff (p:=13) (2*k)
      (GlobalSeparation.norm (contactS13 k))).mp ((contact13_norm_dvd_iff k hk26).mpr hz)
    exact H.resolve_left (contact13_norm_ne_zero k hk26)
  have hP : (13:ℤ)^(5*(2*k)) ≤
      (13:ℤ)^(5*padicValInt 13 (GlobalSeparation.norm (contactS13 k))) := by
    gcongr <;> norm_num
  have hN : GlobalSeparation.norm (contactS13 k) =
      GlobalSeparation.norm (contactW13 k) := by
    rw [contact13_norm_identity,hz,mul_zero,zero_add]
  have hSW : GlobalSeparation.norm (contactS13 k) ≤ 1521*(65:ℤ)^(2*k) :=
    hN.le.trans (contact13_W_bounds k).2
  have hN0 : 0≤GlobalSeparation.norm (contactS13 k) := by
    exact add_nonneg (GlobalSeparation.sq_nonneg (contactS13 k).re)
      (GlobalSeparation.sq_nonneg (contactS13 k).im)
  have hCube : (GlobalSeparation.norm (contactS13 k))^3 ≤
      (1521*(65:ℤ)^(2*k))^3 := by
    gcongr <;> first | exact hN0 | positivity
  exact (not_lt_of_ge (hP.trans (hS.trans hCube)))
    (literature_three_fifths_margin (2*k) (by omega))

-- Exact logical adapter: an explicit bound plus its finite prefix
-- closes the question. The prefix is not inferred from asymptotic
-- existence, and no global S-part estimate is declared as an axiom.
theorem literature_cutoff_closes (K : ℕ)
    (hPrefix : ∀ n : ℕ, n<4+48*K → hard n≠0)
    (hTail : ∀ j : ℕ, K≤j →
      (13:ℤ)^(5*padicValInt 13
        (GlobalSeparation.norm (contactS13 (2+24*j)))) ≤
        (GlobalSeparation.norm (contactS13 (2+24*j)))^3)
    (hK : 2≤K) :
    ∀ n : ℕ, hard n≠0 := by
  intro n hz
  have h48 := hard_ordinary_zero_mod48 n hz
  let j := n/48
  have hn : n=4+48*j := by dsimp [j]; omega
  by_cases hj : j<K
  · exact hPrefix n (by omega) hz
  · have H := literature_three_fifths_excludes_zero (2+24*j)
        (by omega) (hTail j (by omega))
    apply H
    rwa [show 2*(2+24*j)=n by omega]

-- Bajpai--Bennett, Acta Arithmetica 214 (2024), section 3:
-- a necessary matrix hypothesis is full rank on EVERY m-column
-- restriction. State it via the left kernel, invariant under
-- invertible row operations.
def LiteratureFullColumnRank {F : Type*} [Field F] {m N : ℕ}
    (A : Fin m → Fin N → F) : Prop :=
  ∀ J : Finset (Fin N), J.card=m →
    ∀ c : Fin m → F,
      (∀ j ∈ J, ∑ i : Fin m, c i*A i j=0) → ∀ i, c i=0

theorem literature_sparse_row_obstruction
    {F : Type*} [Field F] {m N : ℕ}
    (A : Fin m → Fin N → F) (w : Fin m → F)
    (hw : ∃ i, w i≠0)
    (hGap : m+5≤N)
    [DecidableEq F]
    (hSparse : (Finset.univ.filter
      (fun j : Fin N => (∑ i : Fin m, w i*A i j)≠0)).card≤5) :
    ¬ LiteratureFullColumnRank A := by
  intro hFull
  let z : Fin N → F := fun j => ∑ i : Fin m, w i*A i j
  have hCount : (Finset.univ.filter (fun j : Fin N => z j=0)).card +
      (Finset.univ.filter (fun j : Fin N => z j≠0)).card=N := by
    simpa using
      (Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun j : Fin N => z j=0))
  have hs : (Finset.univ.filter (fun j : Fin N => z j≠0)).card≤5 := hSparse
  have hZero : m≤(Finset.univ.filter (fun j : Fin N => z j=0)).card := by omega
  obtain ⟨J,hJ,hcard⟩ := Finset.exists_subset_card_eq hZero
  have hz : ∀ j ∈ J, ∑ i : Fin m, w i*A i j=0 := by
    intro j hj
    exact (Finset.mem_filter.mp (hJ hj)).2
  obtain ⟨i,hi⟩ := hw
  exact hi (hFull J hcard w hz i)

-- In the X,Y shift grid of the normalized 5-term equation,
-- there are m=(d+1)^2 rows, N=(d+2)^2+(d+1)^2 distinct formal
-- monomials (the Z-layer is disjoint). With |S|=5, the matching
-- criterion (11) fails for every grid size.
theorem literature_xy_shift_grid_fails (d : ℕ) :
    let m := (d+1)^2
    let N := (d+2)^2+(d+1)^2
    2*N≤5*(N-m-1) := by
  dsimp only
  have H : (d+2)^2+(d+1)^2-(d+1)^2-1=(d+2)^2-1 := by omega
  rw [H]
  have E : (d+2)^2=(d+2)^2-1+1 := by
    have : 1≤(d+2)^2 := by nlinarith only [Nat.zero_le d, Nat.zero_le (d*d)]
    omega
  nlinarith only [E, Nat.zero_le d, Nat.zero_le (d*d)]

end DOAMGalois
#print axioms DOAMGalois.literature_three_fifths_margin
#print axioms DOAMGalois.literature_three_fifths_excludes_zero
#print axioms DOAMGalois.literature_cutoff_closes
#print axioms DOAMGalois.literature_sparse_row_obstruction
#print axioms DOAMGalois.literature_xy_shift_grid_fails


namespace DOAMGalois
open GlobalSeparation

-- A primality audit on the actual index, not on the p-adic field
-- element before its integrality has been established.
theorem hard_zero_mod64 (n : ℕ) (hz : hard n=0) :
    n%64=20 := by
  have H := DOAMFinitePrefix.period_reduce_zero 64 64 n (by decide)
    (DOAMFinitePrefix.close_of_mod 64 ⟨8,1⟩ 64 (by decide +kernel) (by decide))
    (DOAMFinitePrefix.close_of_mod 64 ⟨-4,7⟩ 64 (by decide +kernel) (by decide)) hz
  have T : ∀ j : Fin 64, DOAMFinitePrefix.mhard 64 j.val=0 →
      j.val=20 := by decide +kernel
  exact T ⟨n%64,Nat.mod_lt _ (by decide)⟩ H

theorem hard_zero_mod65 (n : ℕ) (hz : hard n=0) :
    n%65=19 := by
  have h48 := hard_ordinary_zero_mod48 n hz
  let j := n/48
  have hn : n=4+48*j := by dsimp [j]; omega
  have ha0 : DOAMFinitePrefix.modG 65 (gp ⟨8,1⟩ (4+48)) =
      DOAMFinitePrefix.modG 65 (gp ⟨8,1⟩ 4) := by
    rw [← DOAMFinitePrefix.mgp_correct 65 ⟨8,1⟩ (4+48),
      ← DOAMFinitePrefix.mgp_correct 65 ⟨8,1⟩ 4]
    decide +kernel
  have hb0 : DOAMFinitePrefix.modG 65 (gp ⟨-4,7⟩ (4+48)) =
      DOAMFinitePrefix.modG 65 (gp ⟨-4,7⟩ 4) := by
    rw [← DOAMFinitePrefix.mgp_correct 65 ⟨-4,7⟩ (4+48),
      ← DOAMFinitePrefix.mgp_correct 65 ⟨-4,7⟩ 4]
    decide +kernel
  have ha : DOAMFinitePrefix.modG 65 (gp ⟨8,1⟩ n)=⟨8,1⟩ := by
    rw [hn]
    exact (match_phase_mod 65 ⟨8,1⟩ 4 48 j ha0).trans (by decide)
  have hb : DOAMFinitePrefix.modG 65 (gp ⟨-4,7⟩ n)=⟨33,56⟩ := by
    rw [hn]
    exact (match_phase_mod 65 ⟨-4,7⟩ 4 48 j hb0).trans (by decide)
  have H := DOAMFinitePrefix.mhard_correct 65 n
  rw [hz,Int.zero_emod] at H
  unfold DOAMFinitePrefix.mhard at H
  rw [DOAMFinitePrefix.mgp_correct,ha,DOAMFinitePrefix.mgp_correct,hb] at H
  change ((n:ℤ)+68*8+2*(4*33-56))%65=0 at H
  have H' : (n:ℤ)%65=19 := by omega
  exact_mod_cast H'

theorem hard_zero_index_not_prime (n : ℕ) (hz : hard n=0) :
    ¬ Nat.Prime n := by
  have h := hard_ordinary_zero_mod48 n hz
  intro hp
  have hd : 2∣n := ⟨n/2,by omega⟩
  rcases hp.eq_one_or_self_of_dvd 2 hd with e|e <;> omega

theorem hard_zero_parameter_gate (j : ℕ) (hz : hard (4+48*j)=0) :
    j%4=3 ∧ j%65=45 := by
  have H := hard_zero_mod64 (4+48*j) hz
  have J := hard_zero_mod65 (4+48*j) hz
  omega

theorem hard_zero_parameter_not_prime (j : ℕ) (hz : hard (4+48*j)=0) :
    ¬ Nat.Prime j := by
  obtain ⟨h4,h65⟩ := hard_zero_parameter_gate j hz
  have hd : 5∣j := ⟨j/5,by omega⟩
  intro hp
  rcases hp.eq_one_or_self_of_dvd 5 hd with e|e <;> omega

-- A stronger witness than a probabilistic primality test:
-- at a putative integral root j, 2 and 3 both violate Fermat
-- modulo the known divisor 5. No assumption of primality of
-- the unknown root is used.
theorem parameter_fermat_witness (j b : ℕ)
    (h4 : j%4=3) (h5 : j%5=0) (hb : b=2 ∨ b=3) :
    b^(j-1)%5=4 := by
  have E : j-1=4*(j/4)+2 := by omega
  have H : ∀ t : ℕ, b^(4*t)%5=1 := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ,Nat.pow_add,Nat.mul_mod,ih]
      rcases hb with rfl|rfl <;> decide
  rw [E,Nat.pow_add,Nat.mul_mod,H]
  rcases hb with rfl|rfl <;> decide

theorem hard_zero_parameter_fermat_fails (j b : ℕ)
    (hz : hard (4+48*j)=0) (hb : b=2 ∨ b=3) :
    b^(j-1)%j≠1 := by
  obtain ⟨h4,h65⟩ := hard_zero_parameter_gate j hz
  have h5 : j%5=0 := by omega
  have hd : 5∣j := ⟨j/5,by omega⟩
  have hw := parameter_fermat_witness j b h4 h5 hb
  intro h
  have H := congrArg (fun x : ℕ => x%5) h
  rw [Nat.mod_mod_of_dvd _ hd,hw] at H
  omega

-- A composite non-pseudoprime natural integer is still a possible
-- integral p-adic root. These tests are necessary restrictions only.
end DOAMGalois
#print axioms DOAMGalois.hard_zero_mod64
#print axioms DOAMGalois.hard_zero_mod65
#print axioms DOAMGalois.hard_zero_index_not_prime
#print axioms DOAMGalois.hard_zero_parameter_gate
#print axioms DOAMGalois.hard_zero_parameter_not_prime
#print axioms DOAMGalois.parameter_fermat_witness
#print axioms DOAMGalois.hard_zero_parameter_fermat_fails


namespace DOAMGalois
open GlobalSeparation
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

-- Apply the index classification to the actual verified 7-adic
-- rational-zero theorem. Rationality is an explicit hypothesis,
-- not inferred from the finite prefix or from compositeness.
theorem rational7_root_composite_nonpseudoprime
    {L : Type*} [NormedField L] [CharZero L] [NormedAlgebra ℚ_[7] L]
    [Algebra ℤ_[7] L] [IsBoundedSMul ℤ_[7] L]
    [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    (i : L) (hi : i^2 = -1) (α : ℤ_[7])
    (hz : hardMahlerF i α=0)
    (hr : ∃ q : ℚ, (q:ℚ_[7])=(α:ℚ_[7])) :
    ∃ j : ℕ, α=(j:ℤ_[7]) ∧ hard (4+48*j)=0 ∧
      j%4=3 ∧ j%65=45 ∧ ¬ Nat.Prime j ∧
      2^(j-1)%j≠1 ∧ 3^(j-1)%j≠1 := by
  obtain ⟨j,hα,hn,hgate⟩ :=
    (hard_mahler_rational_zero_iff i hi α).mp ⟨hz,hr⟩
  obtain ⟨h4,h65⟩ := hard_zero_parameter_gate j hn
  exact ⟨j,hα,hn,h4,h65,hard_zero_parameter_not_prime j hn,
    hard_zero_parameter_fermat_fails j 2 hn (Or.inl rfl),
    hard_zero_parameter_fermat_fails j 3 hn (Or.inr rfl)⟩

end DOAMGalois
#print axioms DOAMGalois.rational7_root_composite_nonpseudoprime


namespace DOAMGalois
open GlobalSeparation

-- Frobenius descent along a prime divisor of the actual Mahler
-- parameter j=p*t. Keep the two possible signs of i^p, so no
-- splitting assumption is needed.
def parameterTwist (r : Bool) (a : G) : G :=
  if r then GlobalSeparation.conj a else a

def parameterReducedG (t : ℕ) (r : Bool) (a : G) : G :=
  mul (gp a 4) (gp (parameterTwist r a) (48*t))

def parameterReduced (t : ℕ) (r : Bool) : ℤ :=
  4+68*(parameterReducedG t r ⟨8,1⟩).re+
    2*(mul ⟨4,1⟩ (parameterReducedG t r ⟨-4,7⟩)).re

theorem descent_eval_mul {F : Type*} [Field F]
    (i : F) (hi : i^2 = -1) (a b : G) :
    hardEvalG i (mul a b) = hardEvalG i a * hardEvalG i b := by
  simp only [hardEvalG,GlobalSeparation.mul,Int.cast_add,Int.cast_sub,Int.cast_mul]
  linear_combination -((a.im:F)*(b.im:F))*hi

theorem descent_eval_pow {F : Type*} [Field F]
    (i : F) (hi : i^2 = -1) (a : G) (n : ℕ) :
    hardEvalG i (gp a n) = (hardEvalG i a)^n := by
  induction n with
  | zero => simp [gp,hardEvalG]
  | succ n ih => rw [gp,descent_eval_mul i hi,ih,pow_succ]

theorem descent_eval_frobenius {F : Type*} [Field F] (p : ℕ) [ExpChar F p]
    (i : F) (a : G) (r : Bool)
    (h : frobenius F p i = if r then -i else i) :
    (hardEvalG i a)^p = hardEvalG i (parameterTwist r a) := by
  change frobenius F p (hardEvalG i a) = _
  simp only [hardEvalG,map_add,map_mul,map_intCast,h]
  cases r <;> simp [parameterTwist,GlobalSeparation.conj] <;> ring

theorem descent_eval_reduced {F : Type*} [Field F] (p : ℕ) [ExpChar F p]
    (i : F) (hi : i^2 = -1) (a : G) (r : Bool) (t : ℕ)
    (h : frobenius F p i = if r then -i else i) :
    hardEvalG i (gp a (4+48*(p*t))) =
      hardEvalG i (parameterReducedG t r a) := by
  rw [descent_eval_pow i hi,parameterReducedG,descent_eval_mul i hi,
    descent_eval_pow i hi,descent_eval_pow i hi]
  rw [show 4+48*(p*t)=4+p*(48*t) by ring,pow_add,pow_mul,
    descent_eval_frobenius p i a r h]

theorem descent_prime_divides_reduced (p t : ℕ) (hp : Nat.Prime p)
    (hz : hard (4+48*(p*t))=0) :
    ∃ r : Bool, (p:ℤ) ∣ parameterReduced t r := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  letI : CharP F p := charP_of_injective_algebraMap
    (algebraMap (ZMod p) F).injective p
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:F) (by decide : 0<(2:ℕ))
  let f := frobenius F p
  have hf : (f i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have H : (f i-i)*(f i+i)=0 := by
    calc
      _ = (f i)^2-i^2 := by ring
      _ = 0 := by rw [hf,hi,sub_self]
  obtain ⟨r,hr⟩ : ∃ r : Bool, f i = if r then -i else i := by
    rcases mul_eq_zero.mp H with H|H
    · exact ⟨false,sub_eq_zero.mp H⟩
    · refine ⟨true,?_⟩
      change f i = -i
      linear_combination H
  have hi' : (-i)^2 = -1 := by rw [neg_sq,hi]
  have hr' : f (-i) = if r then -(-i) else -i := by
    rw [map_neg,hr]
    cases r <;> simp
  have hRe (a : G) :
      (2:F)*(gp a (4+48*(p*t))).re =
        (2:F)*(parameterReducedG t r a).re := by
    have H1 := descent_eval_reduced p i hi a r t hr
    have H2 := descent_eval_reduced p (-i) hi' a r t hr'
    simp only [hardEvalG] at H1 H2
    linear_combination H1+H2
  have hReB :
      (2:F)*(mul ⟨4,1⟩ (gp ⟨-4,7⟩ (4+48*(p*t)))).re =
        (2:F)*(mul ⟨4,1⟩ (parameterReducedG t r ⟨-4,7⟩)).re := by
    have H1 := descent_eval_reduced p i hi ⟨-4,7⟩ r t hr
    have H2 := descent_eval_reduced p (-i) hi' ⟨-4,7⟩ r t hr'
    have M1 : hardEvalG i (mul ⟨4,1⟩ (gp ⟨-4,7⟩ (4+48*(p*t)))) =
        hardEvalG i (mul ⟨4,1⟩ (parameterReducedG t r ⟨-4,7⟩)) := by
      rw [descent_eval_mul i hi,descent_eval_mul i hi,H1]
    have M2 : hardEvalG (-i) (mul ⟨4,1⟩ (gp ⟨-4,7⟩ (4+48*(p*t)))) =
        hardEvalG (-i) (mul ⟨4,1⟩ (parameterReducedG t r ⟨-4,7⟩)) := by
      rw [descent_eval_mul (-i) hi',descent_eval_mul (-i) hi',H2]
    simp only [hardEvalG] at M1 M2
    linear_combination M1+M2
  have hp0 : (p:F)=0 := CharP.cast_eq_zero F p
  have hncast : (((4+48*(p*t):ℕ):ℤ):F)=4 := by
    rw [Int.cast_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,hp0]
    simp
  let castF : ℤ →+* F := Int.castRingHom F
  have hcindex : castF (((4+48*(p*t):ℕ):ℤ))=4 := hncast
  have hcast : (4:F)+68*((gp ⟨8,1⟩ (4+48*(p*t))).re:F)+
      2*((mul ⟨4,1⟩ (gp ⟨-4,7⟩ (4+48*(p*t)))).re:F)=0 := by
    have H := congrArg castF hz
    change castF (hard (4+48*(p*t)))=castF 0 at H
    rw [hard,map_add,map_add,map_mul,map_mul,map_zero] at H
    rw [hcindex] at H
    simpa [castF] using H
  refine ⟨r,(CharP.intCast_eq_zero_iff F p _).mp ?_⟩
  change castF (parameterReduced t r)=0
  rw [parameterReduced,map_add,map_add,map_mul,map_mul]
  have H : (4:F)+68*((parameterReducedG t r ⟨8,1⟩).re:F)+
      2*((mul ⟨4,1⟩ (parameterReducedG t r ⟨-4,7⟩)).re:F)=0 := by
    linear_combination hcast-34*hRe ⟨8,1⟩-hReB
  simpa [castF] using H


theorem descent_reduced_mod65 (t : ℕ) (ht : 1≤t) (r : Bool) :
    parameterReduced t r %65 = if r then 4 else 50 := by
  have plain (a : G)
      (h : DOAMFinitePrefix.modG 65 (gp a 52)=DOAMFinitePrefix.modG 65 (gp a 4)) :
      DOAMFinitePrefix.modG 65 (parameterReducedG t false a)=
        DOAMFinitePrefix.modG 65 (gp a 4) := by
    unfold parameterReducedG parameterTwist
    simp only [Bool.false_eq_true,if_false]
    rw [← DOAMFinitePrefix.gp_add]
    exact match_phase_mod 65 a 4 48 t h
  have reflected (a : G)
      (h : DOAMFinitePrefix.modG 65
        (mul (gp a 4) (gp (GlobalSeparation.conj a) 48))=⟨0,0⟩) :
      DOAMFinitePrefix.modG 65 (parameterReducedG t true a)=⟨0,0⟩ := by
    unfold parameterReducedG parameterTwist
    simp only [if_true]
    rw [show 48*t=48+48*(t-1) by omega,DOAMFinitePrefix.gp_add,← mul_assoc_g,
      ← DOAMFinitePrefix.modG_mul,h]
    simp [DOAMFinitePrefix.modG,GlobalSeparation.mul]
  cases r
  · have ha := plain ⟨8,1⟩ (by decide +kernel)
    have hb := plain ⟨-4,7⟩ (by decide +kernel)
    have ha' := ha.trans (show DOAMFinitePrefix.modG 65 (gp ⟨8,1⟩ 4)=⟨8,1⟩ by decide)
    have hb' := hb.trans (show DOAMFinitePrefix.modG 65 (gp ⟨-4,7⟩ 4)=⟨33,56⟩ by decide)
    have A := congrArg G.re ha'
    have B := congrArg G.re hb'
    have C := congrArg G.im hb'
    change (parameterReducedG t false ⟨8,1⟩).re%65=8 at A
    change (parameterReducedG t false ⟨-4,7⟩).re%65=33 at B
    change (parameterReducedG t false ⟨-4,7⟩).im%65=56 at C
    simp only [parameterReduced,GlobalSeparation.mul,mul_one,Bool.false_eq_true,if_false]
    omega
  · have ha := reflected ⟨8,1⟩ (by decide +kernel)
    have hb := reflected ⟨-4,7⟩ (by decide +kernel)
    have A := congrArg G.re ha
    have B := congrArg G.re hb
    have C := congrArg G.im hb
    change (parameterReducedG t true ⟨8,1⟩).re%65=0 at A
    change (parameterReducedG t true ⟨-4,7⟩).re%65=0 at B
    change (parameterReducedG t true ⟨-4,7⟩).im%65=0 at C
    simp only [parameterReduced,GlobalSeparation.mul,mul_one,if_true]
    omega

theorem descent_reduced_nonzero (t : ℕ) (ht : 1≤t) (r : Bool) :
    parameterReduced t r≠0 := by
  intro h
  have H := descent_reduced_mod65 t ht r
  rw [h] at H
  cases r <;> norm_num at H

theorem descent_reduced_bounds (t : ℕ) (r : Bool) :
    -(82*(65:ℤ)^(2+24*t)) ≤ parameterReduced t r ∧
      parameterReduced t r ≤ 82*(65:ℤ)^(2+24*t) := by
  let R : ℤ := (65:ℤ)^(2+24*t)
  have hR : 0<R := by dsimp [R]; positivity
  have hcoords (a : G) (ha : GlobalSeparation.norm a=65) :
      -R≤(parameterReducedG t r a).re ∧
      (parameterReducedG t r a).re≤R ∧
      -R≤(parameterReducedG t r a).im ∧
      (parameterReducedG t r a).im≤R := by
    have hb : GlobalSeparation.norm (parameterTwist r a)=65 := by
      cases r
      · exact ha
      · simp only [parameterTwist,if_true,GlobalSeparation.norm,GlobalSeparation.conj] at *
        nlinarith only [ha]
    have H : GlobalSeparation.norm (parameterReducedG t r a)=R*R := by
      rw [parameterReducedG,norm_mul,norm_gp,norm_gp,ha,hb,← pow_add]
      dsimp [R]
      rw [show 4+48*t=(2+24*t)+(2+24*t) by omega,pow_add]
    let x := (parameterReducedG t r a).re
    let y := (parameterReducedG t r a).im
    change x*x+y*y=R*R at H
    change -R≤x ∧ x≤R ∧ -R≤y ∧ y≤R
    have hx : 0≤x*x := GlobalSeparation.sq_nonneg x
    have hy : 0≤y*y := GlobalSeparation.sq_nonneg y
    refine ⟨?_,?_,?_,?_⟩ <;> by_contra h
    · have P := mul_pos (show 0< -x-R by omega) (show 0< -x+R by omega)
      nlinarith only [P,H,hy]
    · have P := mul_pos (show 0<x-R by omega) (show 0<x+R by omega)
      nlinarith only [P,H,hy]
    · have P := mul_pos (show 0< -y-R by omega) (show 0< -y+R by omega)
      nlinarith only [P,H,hx]
    · have P := mul_pos (show 0<y-R by omega) (show 0<y+R by omega)
      nlinarith only [P,H,hx]
  obtain ⟨a,b,c,d⟩ := hcoords ⟨8,1⟩ (by decide)
  obtain ⟨e,f,g,h⟩ := hcoords ⟨-4,7⟩ (by decide)
  change -(82*R) ≤ parameterReduced t r ∧ parameterReduced t r ≤ 82*R
  simp only [parameterReduced,GlobalSeparation.mul,mul_one]
  constructor <;> omega

-- Explicit upper bound for a prime divisor in terms of its cofactor.
-- This excludes a family with bounded cofactor, not all composites.
theorem descent_prime_cofactor_bound (p t : ℕ) (hp : Nat.Prime p) (ht : 1≤t)
    (hz : hard (4+48*(p*t))=0) :
    (p:ℤ)≤82*(65:ℤ)^(2+24*t) := by
  obtain ⟨r,q,hq⟩ := descent_prime_divides_reduced p t hp hz
  have hn := descent_reduced_nonzero t ht r
  have hq0 : q≠0 := by intro h; rw [h,mul_zero] at hq; exact hn hq
  have hp0 : 0≤(p:ℤ) := by positivity
  obtain ⟨lo,hi⟩ := descent_reduced_bounds t r
  rw [hq] at lo hi
  rcases lt_or_gt_of_ne hq0 with hneg|hpos
  · have H := mul_nonneg hp0 (show 0≤ -q-1 by omega)
    nlinarith only [H,lo]
  · have H := mul_nonneg hp0 (show 0≤q-1 by omega)
    nlinarith only [H,hi]

end DOAMGalois
#print axioms DOAMGalois.descent_eval_mul
#print axioms DOAMGalois.descent_eval_pow
#print axioms DOAMGalois.descent_eval_frobenius
#print axioms DOAMGalois.descent_eval_reduced
#print axioms DOAMGalois.descent_prime_divides_reduced
#print axioms DOAMGalois.descent_reduced_mod65
#print axioms DOAMGalois.descent_reduced_nonzero
#print axioms DOAMGalois.descent_reduced_bounds
#print axioms DOAMGalois.descent_prime_cofactor_bound


namespace DOAMGalois
open GlobalSeparation

-- Iteration removes the full prime power from the exponent, but
-- it preserves a congruence in characteristic p, NOT modulo p^e.
theorem descent_eval_iterated {F : Type*} [Field F] (p e : ℕ)
    [ExpChar F p] (i : F) (a : G) (r : Bool)
    (h : iterateFrobenius F p e i = if r then -i else i) :
    (hardEvalG i a)^(p^e) = hardEvalG i (parameterTwist r a) := by
  change iterateFrobenius F p e (hardEvalG i a) = _
  simp only [hardEvalG,map_add,map_mul,map_intCast,h]
  cases r <;> simp [parameterTwist,GlobalSeparation.conj] <;> ring

theorem descent_eval_primepower {F : Type*} [Field F] (p e : ℕ)
    [ExpChar F p] (i : F) (hi : i^2 = -1) (a : G) (r : Bool) (t : ℕ)
    (h : iterateFrobenius F p e i = if r then -i else i) :
    hardEvalG i (gp a (4+48*(p^e*t))) =
      hardEvalG i (parameterReducedG t r a) := by
  rw [descent_eval_pow i hi,parameterReducedG,descent_eval_mul i hi,
    descent_eval_pow i hi,descent_eval_pow i hi]
  rw [show 4+48*(p^e*t)=4+p^e*(48*t) by ring,pow_add,pow_mul,
    descent_eval_iterated p e i a r h]

theorem descent_primepower_divides_reduced (p e t : ℕ) (hp : Nat.Prime p) (he : 0<e)
    (hz : hard (4+48*(p^e*t))=0) :
    ∃ r : Bool, (p:ℤ) ∣ parameterReduced t r := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  letI : CharP F p := charP_of_injective_algebraMap
    (algebraMap (ZMod p) F).injective p
  obtain ⟨i,hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1:F) (by decide : 0<(2:ℕ))
  let f := iterateFrobenius F p e
  have hf : (f i)^2 = -1 := by rw [← map_pow,hi,map_neg,map_one]
  have H : (f i-i)*(f i+i)=0 := by
    calc
      _ = (f i)^2-i^2 := by ring
      _ = 0 := by rw [hf,hi,sub_self]
  obtain ⟨r,hr⟩ : ∃ r : Bool, f i = if r then -i else i := by
    rcases mul_eq_zero.mp H with H|H
    · exact ⟨false,sub_eq_zero.mp H⟩
    · refine ⟨true,?_⟩
      change f i = -i
      linear_combination H
  have hi' : (-i)^2 = -1 := by rw [neg_sq,hi]
  have hr' : f (-i) = if r then -(-i) else -i := by
    rw [map_neg,hr]
    cases r <;> simp
  have hRe (a : G) :
      (2:F)*(gp a (4+48*(p^e*t))).re =
        (2:F)*(parameterReducedG t r a).re := by
    have H1 := descent_eval_primepower p e i hi a r t hr
    have H2 := descent_eval_primepower p e (-i) hi' a r t hr'
    simp only [hardEvalG] at H1 H2
    linear_combination H1+H2
  have hReB :
      (2:F)*(mul ⟨4,1⟩ (gp ⟨-4,7⟩ (4+48*(p^e*t)))).re =
        (2:F)*(mul ⟨4,1⟩ (parameterReducedG t r ⟨-4,7⟩)).re := by
    have H1 := descent_eval_primepower p e i hi ⟨-4,7⟩ r t hr
    have H2 := descent_eval_primepower p e (-i) hi' ⟨-4,7⟩ r t hr'
    have M1 : hardEvalG i (mul ⟨4,1⟩ (gp ⟨-4,7⟩ (4+48*(p^e*t)))) =
        hardEvalG i (mul ⟨4,1⟩ (parameterReducedG t r ⟨-4,7⟩)) := by
      rw [descent_eval_mul i hi,descent_eval_mul i hi,H1]
    have M2 : hardEvalG (-i) (mul ⟨4,1⟩ (gp ⟨-4,7⟩ (4+48*(p^e*t)))) =
        hardEvalG (-i) (mul ⟨4,1⟩ (parameterReducedG t r ⟨-4,7⟩)) := by
      rw [descent_eval_mul (-i) hi',descent_eval_mul (-i) hi',H2]
    simp only [hardEvalG] at M1 M2
    linear_combination M1+M2
  have hp0 : (p:F)=0 := CharP.cast_eq_zero F p
  have hncast : (((4+48*(p^e*t):ℕ):ℤ):F)=4 := by
    rw [Int.cast_natCast,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,hp0,zero_pow (Nat.ne_of_gt he)]
    simp
  let castF : ℤ →+* F := Int.castRingHom F
  have hcindex : castF (((4+48*(p^e*t):ℕ):ℤ))=4 := hncast
  have hcast : (4:F)+68*((gp ⟨8,1⟩ (4+48*(p^e*t))).re:F)+
      2*((mul ⟨4,1⟩ (gp ⟨-4,7⟩ (4+48*(p^e*t)))).re:F)=0 := by
    have H := congrArg castF hz
    change castF (hard (4+48*(p^e*t)))=castF 0 at H
    rw [hard,map_add,map_add,map_mul,map_mul,map_zero] at H
    rw [hcindex] at H
    simpa [castF] using H
  refine ⟨r,(CharP.intCast_eq_zero_iff F p _).mp ?_⟩
  change castF (parameterReduced t r)=0
  rw [parameterReduced,map_add,map_add,map_mul,map_mul]
  have H : (4:F)+68*((parameterReducedG t r ⟨8,1⟩).re:F)+
      2*((mul ⟨4,1⟩ (parameterReducedG t r ⟨-4,7⟩)).re:F)=0 := by
    linear_combination hcast-34*hRe ⟨8,1⟩-hReB
  simpa [castF] using H


theorem descent_primepower_cofactor_bound (p e t : ℕ)
    (hp : Nat.Prime p) (he : 0<e) (ht : 1≤t)
    (hz : hard (4+48*(p^e*t))=0) :
    (p:ℤ)≤82*(65:ℤ)^(2+24*t) := by
  obtain ⟨r,q,hq⟩ := descent_primepower_divides_reduced p e t hp he hz
  have hn := descent_reduced_nonzero t ht r
  have hq0 : q≠0 := by intro h; rw [h,mul_zero] at hq; exact hn hq
  have hp0 : 0≤(p:ℤ) := by positivity
  obtain ⟨lo,hi⟩ := descent_reduced_bounds t r
  rw [hq] at lo hi
  rcases lt_or_gt_of_ne hq0 with hneg|hpos
  · have H := mul_nonneg hp0 (show 0≤ -q-1 by omega)
    nlinarith only [H,lo]
  · have H := mul_nonneg hp0 (show 0≤q-1 by omega)
    nlinarith only [H,hi]

-- The compulsory factor 5 occurs exactly once in an integral
-- Mahler root. This is stronger than the previous mod65 gate.
theorem hard_zero_parameter_mod25 (j : ℕ) (hz : hard (4+48*j)=0) :
    j%25=10 := by
  obtain ⟨h4,h65⟩ := hard_zero_parameter_gate j hz
  have hj : j=5*(j/5) := by omega
  have hn : 4+48*j=4+20*(12*(j/5)) := by omega
  have hA0 : DOAMFinitePrefix.modG 25 (gp ⟨8,1⟩ (4+20)) =
      DOAMFinitePrefix.modG 25 (gp ⟨8,1⟩ 4) := by decide +kernel
  have hB0 : DOAMFinitePrefix.modG 25 (gp ⟨-4,7⟩ (4+20)) =
      DOAMFinitePrefix.modG 25 (gp ⟨-4,7⟩ 4) := by decide +kernel
  have ha : DOAMFinitePrefix.modG 25 (gp ⟨8,1⟩ (4+48*j))=⟨13,16⟩ := by
    rw [hn]
    exact (match_phase_mod 25 ⟨8,1⟩ 4 20 (12*(j/5)) hA0).trans (by decide)
  have hb : DOAMFinitePrefix.modG 25 (gp ⟨-4,7⟩ (4+48*j))=⟨3,21⟩ := by
    rw [hn]
    exact (match_phase_mod 25 ⟨-4,7⟩ 4 20 (12*(j/5)) hB0).trans (by decide)
  have H := DOAMFinitePrefix.mhard_correct 25 (4+48*j)
  rw [hz,Int.zero_emod] at H
  unfold DOAMFinitePrefix.mhard at H
  rw [DOAMFinitePrefix.mgp_correct,ha,DOAMFinitePrefix.mgp_correct,hb] at H
  change (((4+48*j:ℕ):ℤ)+68*13+2*(4*3-21))%25=0 at H
  push_cast at H
  have hJ : (j:ℤ)%25=10 := by omega
  exact_mod_cast hJ

theorem hard_zero_parameter_v5 (j : ℕ) (hz : hard (4+48*j)=0) :
    padicValNat 5 j=1 := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have H := hard_zero_parameter_mod25 j hz
  have h0 : j≠0 := by omega
  have h5 : 5^1∣j := ⟨j/5,by norm_num; omega⟩
  have h25 : ¬ 5^2∣j := by
    intro h
    obtain ⟨t,ht⟩ := h
    norm_num at ht
    omega
  have L := (padicValNat_dvd_iff_le (p:=5) h0).mp h5
  have U : ¬ 2≤padicValNat 5 j := by
    intro h
    exact h25 ((padicValNat_dvd_iff_le (p:=5) h0).mpr h)
  omega

end DOAMGalois
#print axioms DOAMGalois.descent_eval_iterated
#print axioms DOAMGalois.descent_eval_primepower
#print axioms DOAMGalois.descent_primepower_divides_reduced
#print axioms DOAMGalois.descent_primepower_cofactor_bound
#print axioms DOAMGalois.hard_zero_parameter_mod25
#print axioms DOAMGalois.hard_zero_parameter_v5


namespace DOAMGalois
open GlobalSeparation

-- A finite certificate at any precision, using the existing kernel-checked
-- binary Gaussian powering routine. No Teichmuller or Frobenius axiom is
-- needed for these concrete modular consequences.
def teichFastReadout (q : ℤ) (n : ℕ) : ℤ :=
  ((n:ℤ)+68*(DOAMFastMod.fastG q ⟨8,1⟩ n).re+
    2*(mul ⟨4,1⟩ (DOAMFastMod.fastG q ⟨-4,7⟩ n)).re)%q

theorem teich_fast_readout_correct (q : ℤ) (n : ℕ) :
    teichFastReadout q n=hard n%q := by
  rw [← DOAMFinitePrefix.mhard_correct]
  simp only [teichFastReadout,DOAMFinitePrefix.mhard,DOAMFastMod.fastG_correct,
    DOAMFinitePrefix.mgp_correct]

theorem teich_phase_certificate (q step L t : ℕ)
    (hL : 0<L) (hdiv : (q:ℤ) ∣ ((step*L:ℕ):ℤ))
    (h1 : (1:ℤ)%(q:ℤ)=1)
    (ha : DOAMFastMod.fastG (q:ℤ) ⟨8,1⟩ (step*L)=⟨1,0⟩)
    (hb : DOAMFastMod.fastG (q:ℤ) ⟨-4,7⟩ (step*L)=⟨1,0⟩)
    (htab : ∀ r : Fin L, teichFastReadout (q:ℤ) (4+step*r.val)≠0) :
    hard (4+step*t)≠0 := by
  intro hz
  have ha' : DOAMFinitePrefix.mgp (q:ℤ) ⟨8,1⟩ (step*L)=⟨1,0⟩ := by
    rw [DOAMFinitePrefix.mgp_correct,← DOAMFastMod.fastG_correct]
    exact ha
  have hb' : DOAMFinitePrefix.mgp (q:ℤ) ⟨-4,7⟩ (step*L)=⟨1,0⟩ := by
    rw [DOAMFinitePrefix.mgp_correct,← DOAMFastMod.fastG_correct]
    exact hb
  have H := DOAMFinitePrefix.period_all (q:ℤ) (step*L)
    (4+step*(t%L)) (t/L) hdiv
    (DOAMFinitePrefix.close_of_mod _ _ _ ha' h1)
    (DOAMFinitePrefix.close_of_mod _ _ _ hb' h1)
  have E : 4+step*(t%L)+(t/L)*(step*L)=4+step*t := by
    calc
      _ = 4+step*(t%L+L*(t/L)) := by ring
      _ = _ := by rw [Nat.mod_add_div]
  rw [E,hz,zero_sub] at H
  have D : (q:ℤ) ∣ hard (4+step*(t%L)) := dvd_neg.mp H
  have Z : teichFastReadout (q:ℤ) (4+step*(t%L))=0 := by
    rw [teich_fast_readout_correct]
    exact Int.emod_eq_zero_of_dvd D
  exact htab ⟨t%L,Nat.mod_lt _ hL⟩ Z

-- The two lists are exhaustive for the primes 3..199 other than 5 and 13.
-- Check each finite phase table separately, then audit the public aggregate.
private theorem teich_no_factor_3 (t : ℕ) :
    hard (4+144*t)≠0 :=
  teich_phase_certificate 9 144 1 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_7 (t : ℕ) :
    hard (4+336*t)≠0 :=
  teich_phase_certificate 7 336 1 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_11 (t : ℕ) :
    hard (4+528*t)≠0 :=
  teich_phase_certificate 11 528 5 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_17 (t : ℕ) :
    hard (4+816*t)≠0 :=
  teich_phase_certificate 17 816 1 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_23 (t : ℕ) :
    hard (4+1104*t)≠0 :=
  teich_phase_certificate 23 1104 11 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_29 (t : ℕ) :
    hard (4+1392*t)≠0 :=
  teich_phase_certificate 29 1392 7 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_37 (t : ℕ) :
    hard (4+1776*t)≠0 :=
  teich_phase_certificate 37 1776 3 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_41 (t : ℕ) :
    hard (4+1968*t)≠0 :=
  teich_phase_certificate 41 1968 5 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_47 (t : ℕ) :
    hard (4+2256*t)≠0 :=
  teich_phase_certificate 47 2256 46 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_53 (t : ℕ) :
    hard (4+2544*t)≠0 :=
  teich_phase_certificate 53 2544 13 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_61 (t : ℕ) :
    hard (4+2928*t)≠0 :=
  teich_phase_certificate 61 2928 5 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_71 (t : ℕ) :
    hard (4+3408*t)≠0 :=
  teich_phase_certificate 71 3408 105 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_73 (t : ℕ) :
    hard (4+3504*t)≠0 :=
  teich_phase_certificate 73 3504 3 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_79 (t : ℕ) :
    hard (4+3792*t)≠0 :=
  teich_phase_certificate 79 3792 130 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_89 (t : ℕ) :
    hard (4+4272*t)≠0 :=
  teich_phase_certificate 89 4272 11 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_97 (t : ℕ) :
    hard (4+4656*t)≠0 :=
  teich_phase_certificate 97 4656 2 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_101 (t : ℕ) :
    hard (4+4848*t)≠0 :=
  teich_phase_certificate 101 4848 25 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_109 (t : ℕ) :
    hard (4+5232*t)≠0 :=
  teich_phase_certificate 109 5232 9 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_113 (t : ℕ) :
    hard (4+5424*t)≠0 :=
  teich_phase_certificate 113 5424 7 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_137 (t : ℕ) :
    hard (4+6576*t)≠0 :=
  teich_phase_certificate 137 6576 17 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_173 (t : ℕ) :
    hard (4+8304*t)≠0 :=
  teich_phase_certificate 173 8304 43 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_181 (t : ℕ) :
    hard (4+8688*t)≠0 :=
  teich_phase_certificate 181 8688 15 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_193 (t : ℕ) :
    hard (4+9264*t)≠0 :=
  teich_phase_certificate 193 9264 4 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_factor_197 (t : ℕ) :
    hard (4+9456*t)≠0 :=
  teich_phase_certificate 197 9456 49 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
private theorem teich_no_square_19 (t : ℕ) :
    hard (4+17328*t)≠0 :=
  teich_phase_certificate 361 17328 15 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_31 (t : ℕ) :
    hard (4+46128*t)≠0 :=
  teich_phase_certificate 961 46128 20 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_43 (t : ℕ) :
    hard (4+88752*t)≠0 :=
  teich_phase_certificate 1849 88752 77 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_59 (t : ℕ) :
    hard (4+167088*t)≠0 :=
  teich_phase_certificate 3481 167088 145 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_67 (t : ℕ) :
    hard (4+215472*t)≠0 :=
  teich_phase_certificate 4489 215472 187 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_83 (t : ℕ) :
    hard (4+330672*t)≠0 :=
  teich_phase_certificate 6889 330672 287 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_103 (t : ℕ) :
    hard (4+509232*t)≠0 :=
  teich_phase_certificate 10609 509232 221 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_107 (t : ℕ) :
    hard (4+549552*t)≠0 :=
  teich_phase_certificate 11449 549552 477 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_127 (t : ℕ) :
    hard (4+774192*t)≠0 :=
  teich_phase_certificate 16129 774192 336 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_131 (t : ℕ) :
    hard (4+823728*t)≠0 :=
  teich_phase_certificate 17161 823728 715 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_139 (t : ℕ) :
    hard (4+927408*t)≠0 :=
  teich_phase_certificate 19321 927408 805 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_149 (t : ℕ) :
    hard (4+1065648*t)≠0 :=
  teich_phase_certificate 22201 1065648 37 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_151 (t : ℕ) :
    hard (4+1094448*t)≠0 :=
  teich_phase_certificate 22801 1094448 475 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_157 (t : ℕ) :
    hard (4+1183152*t)≠0 :=
  teich_phase_certificate 24649 1183152 13 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_163 (t : ℕ) :
    hard (4+1275312*t)≠0 :=
  teich_phase_certificate 26569 1275312 1107 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_167 (t : ℕ) :
    hard (4+1338672*t)≠0 :=
  teich_phase_certificate 27889 1338672 581 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_179 (t : ℕ) :
    hard (4+1537968*t)≠0 :=
  teich_phase_certificate 32041 1537968 1335 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_191 (t : ℕ) :
    hard (4+1751088*t)≠0 :=
  teich_phase_certificate 36481 1751088 760 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem teich_no_square_199 (t : ℕ) :
    hard (4+1900848*t)≠0 :=
  teich_phase_certificate 39601 1900848 825 t (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem teich_small_prime_exclusions (p j : ℕ)
    (hp : p ∈ [3,7,11,17,23,29,37,41,47,53,61,71,73,79,89,97,101,109,113,137,173,181,193,197])
    (hz : hard (4+48*j)=0) : ¬ p∣j := by
  rintro ⟨t,rfl⟩
  rw [show 4+48*(p*t)=4+(48*p)*t by ring] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact teich_no_factor_3 t hz
  · exact teich_no_factor_7 t hz
  · exact teich_no_factor_11 t hz
  · exact teich_no_factor_17 t hz
  · exact teich_no_factor_23 t hz
  · exact teich_no_factor_29 t hz
  · exact teich_no_factor_37 t hz
  · exact teich_no_factor_41 t hz
  · exact teich_no_factor_47 t hz
  · exact teich_no_factor_53 t hz
  · exact teich_no_factor_61 t hz
  · exact teich_no_factor_71 t hz
  · exact teich_no_factor_73 t hz
  · exact teich_no_factor_79 t hz
  · exact teich_no_factor_89 t hz
  · exact teich_no_factor_97 t hz
  · exact teich_no_factor_101 t hz
  · exact teich_no_factor_109 t hz
  · exact teich_no_factor_113 t hz
  · exact teich_no_factor_137 t hz
  · exact teich_no_factor_173 t hz
  · exact teich_no_factor_181 t hz
  · exact teich_no_factor_193 t hz
  · exact teich_no_factor_197 t hz

theorem teich_small_prime_square_exclusions (p j : ℕ)
    (hp : p ∈ [19,31,43,59,67,83,103,107,127,131,139,149,151,157,163,167,179,191,199])
    (hz : hard (4+48*j)=0) : ¬ p^2∣j := by
  rintro ⟨t,rfl⟩
  rw [show 4+48*(p^2*t)=4+(48*p^2)*t by ring] at hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact teich_no_square_19 t hz
  · exact teich_no_square_31 t hz
  · exact teich_no_square_43 t hz
  · exact teich_no_square_59 t hz
  · exact teich_no_square_67 t hz
  · exact teich_no_square_83 t hz
  · exact teich_no_square_103 t hz
  · exact teich_no_square_107 t hz
  · exact teich_no_square_127 t hz
  · exact teich_no_square_131 t hz
  · exact teich_no_square_139 t hz
  · exact teich_no_square_149 t hz
  · exact teich_no_square_151 t hz
  · exact teich_no_square_157 t hz
  · exact teich_no_square_163 t hz
  · exact teich_no_square_167 t hz
  · exact teich_no_square_179 t hz
  · exact teich_no_square_191 t hz
  · exact teich_no_square_199 t hz

-- Arithmetic endpoint of the cyclotomic norm argument. The local
-- Teichmuller expansion and norm divisibility are explicit premises;
-- they are not yet a formal theorem in this module.
theorem teich_norm_exponent_bound (p e D N : ℕ)
    (hp : 3≤p) (hD : 0<D) (hlo : p^e≤N) (hhi : N≤330000^D) :
    e<12*D := by
  have H : (330000:ℕ)^D < (3^12)^D := by
    exact Nat.pow_lt_pow_left (by decide) (by omega)
  have J : (3^12)^D≤(p^12)^D := by gcongr
  have K : (330000:ℕ)^D < p^(12*D) := by
    calc
      _ < (3^12)^D := H
      _ ≤ (p^12)^D := J
      _ = _ := by rw [pow_mul]
  by_contra he
  have P : p^(12*D)≤p^e := by gcongr <;> omega
  exact (not_lt_of_ge (P.trans (hlo.trans hhi))) K


-- Explicit exceptional prime: a second power is locally admissible,
-- but the complete cube phase table contains no zero.
theorem teich_no_cube_263 (t : ℕ) :
    hard (4+873189456*t)≠0 :=
  teich_phase_certificate 18191447 873189456 1441 t
    (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem teich_263_cube_excluded (j : ℕ)
    (hz : hard (4+48*j)=0) : ¬ (263:ℕ)^3 ∣ j := by
  rintro ⟨t,rfl⟩
  rw [show 4+48*(263^3*t)=4+873189456*t by ring] at hz
  exact teich_no_cube_263 t hz

end DOAMGalois
#print axioms DOAMGalois.teich_fast_readout_correct
#print axioms DOAMGalois.teich_phase_certificate
#print axioms DOAMGalois.teich_small_prime_exclusions
#print axioms DOAMGalois.teich_small_prime_square_exclusions
#print axioms DOAMGalois.teich_norm_exponent_bound

#print axioms DOAMGalois.teich_no_cube_263
#print axioms DOAMGalois.teich_263_cube_excluded


namespace DOAMGalois

-- Explicit arithmetic endpoint only. These factor lists encode the audited
-- finite caps; this does not assert that every zero parameter divides them.
def teichInitialProduct : ℕ :=
  ([5, 19, 31, 43, 59, 67, 83, 103, 107, 127, 131, 139,
  149, 151, 157, 163, 167, 179, 191, 199, 211, 223, 227, 239,
  251, 263, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379,
  383, 419, 431, 439, 443, 461, 463, 467, 479, 487, 491, 499,
  503, 523, 547, 563, 571, 587, 599, 607, 619, 631, 641, 643,
  647, 659, 683, 691, 719, 739, 743, 751, 761, 773, 787, 811,
  821, 823, 827, 839, 859, 863, 883, 887, 907, 919, 947, 953,
  967, 983, 997] : List ℕ).prod

def teichJointProduct : ℕ :=
  ([5, 59, 107, 127, 149, 163, 167, 179, 227, 263, 263, 283,
  331, 347, 359, 367, 383, 419, 439, 443, 463, 487, 499, 523,
  563, 571, 587, 607, 619, 631, 643, 683, 691, 719, 739, 743,
  773, 787, 823, 827, 839, 859, 863, 887, 907, 947, 967, 983,
  997] : List ℕ).prod

theorem teich_initial_bit_budget :
    2^736 ≤ teichInitialProduct ∧ teichInitialProduct < 2^737 ∧
    2^742 ≤ 4+48*teichInitialProduct ∧
    4+48*teichInitialProduct < 2^743 := by decide +kernel

theorem teich_joint_bit_budget :
    2^427 ≤ teichJointProduct ∧ teichJointProduct < 2^428 ∧
    2^432 ≤ 4+48*teichJointProduct ∧
    4+48*teichJointProduct < 2^433 := by decide +kernel

-- The divisibility hypotheses are explicit: formal derivation of the
-- full prime-cap tables and joint propagation remains a separate task.
theorem teich_initial_index_bound (j : ℕ)
    (hdiv : j ∣ teichInitialProduct) : 4+48*j < 2^743 := by
  have hj : j ≤ teichInitialProduct :=
    Nat.le_of_dvd (by decide +kernel) hdiv
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 48 hj) 4)
    teich_initial_bit_budget.2.2.2

theorem teich_joint_index_bound (j : ℕ)
    (hdiv : j ∣ teichJointProduct) : 4+48*j < 2^433 := by
  have hj : j ≤ teichJointProduct :=
    Nat.le_of_dvd (by decide +kernel) hdiv
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_left 48 hj) 4)
    teich_joint_bit_budget.2.2.2

theorem teich_263_phase_link : (263*1031 : ℕ)%1441=245 := by decide

end DOAMGalois

#print axioms DOAMGalois.teich_initial_bit_budget
#print axioms DOAMGalois.teich_joint_bit_budget
#print axioms DOAMGalois.teich_initial_index_bound
#print axioms DOAMGalois.teich_joint_index_bound
#print axioms DOAMGalois.teich_263_phase_link
