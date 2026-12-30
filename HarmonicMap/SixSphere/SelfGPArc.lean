module

public import HarmonicMap.SixSphere.SelfSignedLaw
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reciprocal weight in the fourth projection estimate

III.4A.6, `main.tex` lines 14064–14079. After inserting the signed
height density the integrand has a polynomial part and one arctangent
primitive. The sine of the complementary angle bounds the endpoint.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem gp_arctan_five : Real.arctan 5 ≤ 1.375 := by
  have hi := Real.arctan_inv_of_pos (show (0 : ℝ) < 5 by norm_num)
  have hs := Real.sin_le (Real.arctan_nonneg.mpr (show 0 ≤ (5 : ℝ)⁻¹ by norm_num))
  rw [Real.sin_arctan] at hs
  have hl : 0.196 ≤ (5 : ℝ)⁻¹ / Real.sqrt (1 + ((5 : ℝ)⁻¹) ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
  linarith only [hi, hl.trans hs, Real.pi_lt_d4]

/-- The integral I of the squared radius divided by squared height plus 1/25. -/
theorem self_gp_arc (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (1 - t ^ 2) / (t ^ 2 + 1 / 25) ∂ν) < 10.18 := by
  intro ν
  let F := fun t : ℝ => 5 * (26 / 25) ^ 3 * Real.arctan (5 * t) -
    (1951 / 625) * t + (76 / 75) * t ^ 3 - (1 / 5) * t ^ 5
  let g := fun t : ℝ => (1 - t ^ 2) ^ 2 * ((1 - t ^ 2) / (t ^ 2 + 1 / 25))
  have hc : Continuous g := by
    have h : Continuous fun t : ℝ => 1 - t ^ 2 := continuous_const.sub (continuous_id.pow 2)
    exact (h.pow 2).mul (h.div ((continuous_id.pow 2).add continuous_const) (fun t => by
      change t ^ 2 + 1 / 25 ≠ 0
      positivity))
  have hd (t : ℝ) : HasDerivAt F (g t) t := by
    have h₁ := ((hasDerivAt_id' t).const_mul 5).arctan.const_mul (5 * (26 / 25) ^ 3)
    have h₂ := (hasDerivAt_id' t).const_mul (1951 / 625)
    have h₃ := (hasDerivAt_pow 3 t).const_mul (76 / 75)
    have h₅ := (hasDerivAt_pow 5 t).const_mul (1 / 5)
    refine (((h₁.sub h₂).add h₃).sub h₅).congr_deriv ?_
    unfold g
    norm_num
    field_simp
    ring
  unfold ν
  rw [self_signed_law a ha, self_signed_density,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  norm_num [F, Real.arctan_neg]
  linarith only [gp_arctan_five]

end HarmonicMap
