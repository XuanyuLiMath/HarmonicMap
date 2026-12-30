module

public import HarmonicMap.SixSphere.SelfGapOdd
public import HarmonicMap.SixSphere.SelfSignedLaw
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The ordinary radial gap at the equator

III.4E.3, `main.tex` lines 15336–15350. The second division of III.2D.1
with exponent one gives the radial contribution to the odd diagonal.
Vanishing at the equator suffices for the division by height.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- A radial function vanishing at zero has ordinary radial gap six. -/
theorem self_wd_radial_six {f D : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1))
    (hD : ContinuousOn D (Icc (-1) 1)) (h₀ : f 0 = 0)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    (∫ t in (-1 : ℝ)..1, 6 * (1 - t ^ 2) ^ 2 * f t ^ 2) ≤
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * D t ^ 2 := by
  have hg := self_gap_odd_second 1 hf hD h₀ hd
  norm_num at hg
  have cq : ContinuousOn (dslope f 0) (Icc (-1) 1) :=
    (continuousOn_dslope (Icc_mem_nhds (by norm_num) (by norm_num))).2
      ⟨hf, (hd 0 (by norm_num)).differentiableAt⟩
  let R := fun t => (1 - t ^ 2) * (6 * (1 - t ^ 2) * f t ^ 2 +
    (D t - (1 - t ^ 2) * dslope f 0 t) ^ 2)
  have cR : ContinuousOn R (Icc (-1) 1) := by unfold R; fun_prop
  have cL : ContinuousOn (fun t => 6 * (1 - t ^ 2) ^ 2 * f t ^ 2) (Icc (-1) 1) := by
    fun_prop
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  rw [hg]
  refine le_trans (b := ∫ t in (-1 : ℝ)..1, R t) ?_ (le_of_eq ?_)
  · apply intervalIntegral.integral_mono_on hab (cL.intervalIntegrable_of_Icc hab)
      (cR.intervalIntegrable_of_Icc hab)
    intro t ht
    have hs : 0 ≤ 1 - t ^ 2 := by
      linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)]
    unfold R
    linarith only [mul_nonneg hs (sq_nonneg (D t - (1 - t ^ 2) * dslope f 0 t))]
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with t ht _
    unfold R
    rw [dslope_of_ne f ht, slope_def_field, h₀, sub_zero, sub_zero]

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Gap six in the signed height law of a unit axis. -/
theorem self_wd_radial_six_height (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1)) (h₀ : f 0 = 0)
    (hd : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    6 * (∫ t, f t ^ 2 ∂ν) ≤ ∫ t, D t ^ 2 / (1 - t ^ 2) ∂ν := by
  intro ν
  have h (s x : ℝ) : s ^ 2 * (x / s) = s * x := by
    by_cases hs : s = 0
    · simp [hs]
    rw [sq, mul_assoc, mul_div_cancel₀ _ hs]
  unfold ν
  rw [self_signed_law a ha, self_signed_density, self_signed_density,
    mul_left_comm, ← intervalIntegral.integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp_rw [h]
  simpa only [mul_assoc] using self_wd_radial_six hf hD h₀ hd

end HarmonicMap
