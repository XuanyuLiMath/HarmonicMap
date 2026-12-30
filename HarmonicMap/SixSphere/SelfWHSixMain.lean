module

public import HarmonicMap.SixSphere.SelfWHSixCauchy
import Mathlib.Tactic.Ring

/-!
# The projection of the low source

III.4F.2 of `main.tex`. A single profile h times a fixed first harmonic
detects only the scalar projection of the source onto h.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The low projection is estimated before applying Cauchy to the remaining terms. -/
theorem self_wh_six_main (a : 𝔼) (ha : ‖a‖ = 1) {f h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (-1) 1)) (w v : 𝓗) (c : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := ∫ t, h t * f t ∂ν
    let U := fun t => h t • v
    c * (∫ t, h t ^ 2 ∂ν) = 1 →
    c * p ^ 2 ≤ b ^ 2 →
    |∫ t, f t * ⟪U t, w⟫ ∂ν| ≤ b * Real.sqrt (∫ t, ‖U t‖ ^ 2 ∂ν) * ‖w‖ := by
  intro ν p U hc hp
  let F := fun t => c * p * h t
  have hi : ContinuousOn F (Icc (-1) 1) := continuousOn_const.mul hh
  have hu : ContinuousOn U (Icc (-1) 1) := hh.smul continuousOn_const
  have hs : (∫ t, F t ^ 2 ∂ν) ≤ b ^ 2 := by
    have h : (∫ t, F t ^ 2 ∂ν) = c * p ^ 2 := by
      unfold F
      simp only [mul_pow, integral_const_mul]
      rw [show c ^ 2 * p ^ 2 * (∫ t, h t ^ 2 ∂ν) =
        c * p ^ 2 * (c * (∫ t, h t ^ 2 ∂ν)) by ring, hc, mul_one]
    exact h.trans_le hp
  have he : (∫ t, f t * ⟪U t, w⟫ ∂ν) = ∫ t, F t * ⟪U t, w⟫ ∂ν := by
    have e₁ (t) : f t * ⟪U t, w⟫ = h t * f t * ⟪v, w⟫ := by
      rw [show U t = h t • v from rfl, real_inner_smul_left]
      ring
    have e₂ (t) : F t * ⟪U t, w⟫ = h t ^ 2 * (c * p * ⟪v, w⟫) := by
      unfold F U
      rw [real_inner_smul_left]
      ring
    simp_rw [e₁, e₂]
    rw [integral_mul_const, integral_mul_const]
    change p * ⟪v, w⟫ = _
    rw [mul_assoc c, ← mul_assoc _ c, mul_comm _ c, hc, one_mul]
  rw [he]
  exact self_wh_six_cauchy a ha hi hu w hb hs

end HarmonicMap
