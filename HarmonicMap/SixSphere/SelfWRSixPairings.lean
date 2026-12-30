module

public import HarmonicMap.SixSphere.SelfWRSixEndpoints
public import HarmonicMap.SixSphere.SelfWRSixInterpolate
public import HarmonicMap.SixSphere.SelfWRSixProjection
public import HarmonicMap.SixSphere.SelfWRFiveGram
import Mathlib.Tactic.FunProp

/-!
# Projected pairings with the even weak remainder

III.4B.1–3, (WR5) and (WR6) of `main.tex`. Use both endpoint
estimates on the same remainder and retain the full Gram bound.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Both projected estimates in the form used by (WR5). -/
theorem self_wr_six_pairings (a : 𝔼) (ha : ‖a‖ = 1) (b Y : ℝ)
    {η : ℝ → ℝ} (hη : ContinuousOn η (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A := fun t : ℝ => selfWRSixA b Y (t ^ 2)
    let C := ∫ t, selfWRSixW (t ^ 2) * A t * selfWRSixF b Y (t ^ 2) ∂ν
    let c := C / (25 / 28)
    let R := selfWRSixR b Y
    let E := ∫ t, η t ^ 2 ∂ν
    0 < R → R ≤ 1 → (∫ t, η t ∂ν) = 0 → (∫ t, (t ^ 2 - 1 / 7) * η t ∂ν) = 0 →
      (∫ t, Real.sqrt (1 - t ^ 2) * A t * η t ∂ν) ^ 2 ≤ (0.38 * b ^ 2 + 0.04 * Y ^ 2) * E ∧
      (∫ t, selfWRSixK b Y c (t ^ 2) * η t ∂ν) ^ 2 ≤ (0.07 * b ^ 2 + 0.215 * Y ^ 2) * E := by
  intro ν A C c R E hr hr' hm hx
  have he : 0 ≤ E := integral_nonneg fun _ => sq_nonneg _
  have hp (i : ℝ) := self_wr_six_projection a ha
    (self_wr_six_b_continuous b Y C i).continuousOn hη hm hx
  obtain ⟨h₀, h₁⟩ := self_wr_six_endpoints a ha b Y
  have hf : Continuous fun t => Real.sqrt (1 - t ^ 2) * A t := by
    unfold A selfWRSixA
    fun_prop
  exact ⟨(self_wr_six_projection a ha hf.continuousOn hη hm hx).trans
      (mul_le_mul_of_nonneg_right (self_wr_five_gram a ha b Y) he),
    self_wr_six_interpolate a ha b Y C hη hr hr'
      ((hp 0).trans (mul_le_mul_of_nonneg_right h₀ he))
      ((hp 1).trans (mul_le_mul_of_nonneg_right h₁ he))⟩

end HarmonicMap
