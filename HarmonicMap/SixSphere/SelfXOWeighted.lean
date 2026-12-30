module

public import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# Weighted strong remainder in the low products

III.4D.3, `main.tex` lines 14995–15011. After multiplying by the squared
radius, the squared norm has just one reciprocal moment. The vector
mass then controls every scalar pairing with the remainder.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The weighted strong mass is finite and bounds each directional second moment. -/
theorem self_xo_weighted (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → 𝔽}
    (hf : ContinuousOn F (Icc (-1) 1)) (m b j : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let η := fun t => F t - (m + ((s t)⁻¹ - 5 / 4) • b)
    let Δ := ∫ t, s t * ‖η t‖ ^ 2 ∂ν
    Integrable (fun t => s t * ‖η t‖ ^ 2) ν ∧ 0 ≤ Δ ∧
      (∫ t, s t * ⟪η t, j⟫ ^ 2 ∂ν) ≤ Δ * ‖j‖ ^ 2 := by
  intro ν s η Δ
  let U := fun t => F t - (m - (5 / 4 : ℝ) • b)
  let P := fun t => s t * ‖U t‖ ^ 2 - 2 * ⟪U t, b⟫
  let V := fun t : ℝ => (t ^ 2) ^ 0 / s t
  have iV : Integrable V ν := (self_even_moments a ha 0).1
  have iP : Integrable P ν := self_pair_integrable a ha (by unfold P s U; fun_prop)
  have hs : ∀ᵐ t ∂ν, 0 < s t := (self_angular_poles a ha).1
  have hi : Integrable (fun t => s t * ‖η t‖ ^ 2) ν := by
    refine (iP.add (iV.mul_const (‖b‖ ^ 2))).congr ?_
    filter_upwards [hs] with t ht
    have hη : η t = U t - (s t)⁻¹ • b := by
      unfold η U
      rw [sub_smul]
      abel
    rw [hη, norm_sub_sq_real (U t) ((s t)⁻¹ • b), real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [Pi.add_apply, P, V, pow_zero]
    field_simp
  refine ⟨hi, integral_nonneg_of_ae ?_, ?_⟩
  · filter_upwards [hs] with t ht
    exact mul_nonneg ht.le (sq_nonneg _)
  · unfold Δ
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg ?_ (hi.mul_const _) ?_
    · filter_upwards [hs] with t ht
      exact mul_nonneg ht.le (sq_nonneg _)
    · filter_upwards [hs] with t ht
      rw [mul_assoc, ← mul_pow, ← sq_abs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2) ht.le

end HarmonicMap
