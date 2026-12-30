module

public import HarmonicMap.Defs.SelfAK
public import HarmonicMap.SixSphere.SelfMultiplierProjection
import HarmonicMap.SixSphere.SelfMultiplierOperator
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lowering the odd average against the quadratic multiplier

III.5D.3 of `main.tex`. Testing the degree-one component against each
linear coordinate gives the vector fourth moment. The trace-free
operator estimate then bounds the normalized lowering projection.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Fourth moment of the normalized angular quadratic against a linear coordinate. -/
theorem self_oc_theta (K : 𝕄) (hs : Kᵀ = K) (ht : K.trace = 0) (F : 𝔽) :
    (∫ η : 𝕋, (selfAKTheta K η * ⟪(η : 𝔽), F⟫) • (η : 𝔽) ∂σ) =
      (Real.sqrt 24 / 24) • Matrix.toEuclideanLin K F := by
  let L := Matrix.toEuclideanLin K
  have hc : Continuous fun η : 𝕋 => L η :=
    L.continuous_of_finiteDimensional.comp continuous_subtype_val
  have cθ : Continuous fun η : 𝕋 => selfAKTheta K η := by
    unfold selfAKTheta
    exact continuous_const.mul (continuous_subtype_val.inner (𝕜 := ℝ) hc)
  have cF : Continuous fun η : 𝕋 => ⟪(η : 𝔽), F⟫ :=
    continuous_subtype_val.inner (𝕜 := ℝ) continuous_const
  have hi : Integrable (fun η : 𝕋 => (selfAKTheta K η * ⟪(η : 𝔽), F⟫) • (η : 𝔽)) σ :=
    integrable_sphere_of_continuous 5 _ ((cθ.mul cF).smul continuous_subtype_val)
  refine ext_inner_left ℝ fun v => ?_
  let φ := harmonicProj 5 2 (fun η : 𝕋 => ⟪(η : 𝔽), L η⟫)
  obtain ⟨hφ, hd⟩ := self_multiplier_projection K hs ht
  obtain ⟨ψ, hψ, hv, -⟩ := exists_linear_mem (d := 5) v
  have hK : K.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hs]
  have hL := isSymmetric_toEuclideanLin_iff.mpr hK
  have hF : ⇑(dirStep 5 1 F φ) =ᵐ[σ] fun η => ⟪(η : 𝔽), L F⟫ / 4 := by
    filter_upwards [hd F] with η h
    rw [h, ← hL F (η : 𝔽), real_inner_comm]
  have hm : ⇑(sphereMul 5 F ψ) =ᵐ[σ] fun η => ⟪(η : 𝔽), F⟫ * ⟪(η : 𝔽), v⟫ := by
    filter_upwards [coeFn_sphereMul 5 F ψ, hv] with η h h'
    rw [h, h']
  have h := inner_dirStep_left 1 F φ hψ
  rw [inner_eq_integral_of_aeeq _ _ hF hv, inner_eq_integral_of_aeeq _ _ hφ hm] at h
  rw [← integral_inner hi, real_inner_smul_right, real_inner_comm (L F) v]
  calc
    _ = Real.sqrt 24 * (∫ η : 𝕋, ⟪(η : 𝔽), L η⟫ *
        (⟪(η : 𝔽), F⟫ * ⟪(η : 𝔽), v⟫) ∂σ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      simp only [real_inner_smul_right, real_inner_comm (η : 𝔽) v, selfAKTheta, L, mul_assoc]
    _ = _ := by
      rw [← h]
      simp only [div_mul_eq_mul_div, integral_div, sphere_inner_moment, Nat.cast_ofNat]
      ring

/-- The lowering map costs at most half the Frobenius norm of the multiplier. -/
theorem self_oc_theta_operator (K : 𝕄) (hs : Kᵀ = K) (ht : K.trace = 0) (F : 𝔽) :
    ‖(Real.sqrt 24 / (4 * Real.sqrt 5)) • Matrix.toEuclideanLin K F‖ ≤ ‖K‖ / 2 * ‖F‖ := by
  by_cases hz : K = 0
  · simp [hz]
  have hn : ‖K‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  let T := (Real.sqrt 24 / ‖K‖) • K
  have h₁ : Tᵀ = T := by unfold T; rw [transpose_smul, hs]
  have h₂ : T.trace = 0 := by unfold T; rw [trace_smul, ht, smul_zero]
  have h₃ : ‖T‖ ^ 2 = 24 := by
    unfold T
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_pow, div_mul_cancel₀ _ hn,
      Real.sq_sqrt (by norm_num)]
  have h := mul_le_mul_of_nonneg_left (self_multiplier_operator T h₁ h₂ h₃ F) (sq_nonneg ‖K‖)
  unfold T at h
  rw [map_smul, LinearMap.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hn, Real.sq_sqrt (by norm_num)] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
    Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  linarith only [h]

/-- The numerical cost on the lowering quadratic in III.5D.3. -/
theorem self_oc_theta_bound (K : 𝕄) (hs : Kᵀ = K) (ht : K.trace = 0)
    {p : ℝ} (hk : ‖K‖ ≤ 7.114 * p) (F : 𝔽) :
    ‖(Real.sqrt 24 / (4 * Real.sqrt 5)) • Matrix.toEuclideanLin K F‖ ≤ 3.56 * p * ‖F‖ := by
  refine (self_oc_theta_operator K hs ht F).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  linarith only [hk, norm_nonneg K]

end HarmonicMap
