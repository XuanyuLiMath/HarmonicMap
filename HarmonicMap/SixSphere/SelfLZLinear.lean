module

public import HarmonicMap.Defs.SelfLZ
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Ring

/-!
# Combining the weighted rows of (6B.5)

III.6B.3 and III.6C.3 of `main.tex`. Each pair of coefficients
acts on the same field and weighted derivative.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- A constant weight scales both coefficients of the radial form. -/
theorem self_lz_scale (ν : Measure ℝ) (W D : ℝ → ℝ) (b : ℝ) (P Z : ℝ → ℝ) :
    b * selfLZForm ν P Z W D = selfLZForm ν (fun r => b * P r) (fun r => b * Z r) W D := by
  dsimp only [selfLZForm]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  ring

/-- The two weighted rows can be combined before integration on the height law. -/
theorem self_lz_linear (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (b c : ℝ) {P Z Q R : ℝ → ℝ} (hp : Continuous P) (hz : Continuous Z)
    (hq : Continuous Q) (hr : Continuous R) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    b * selfLZForm ν P Z W D + c * selfLZForm ν Q R W D =
      selfLZForm ν (fun r => b * P r + c * Q r) (fun r => b * Z r + c * R r) W D := by
  dsimp only [selfLZForm]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add]
  · apply integral_congr_ae
    filter_upwards with t
    ring
  · apply self_pair_integrable a ha
    unfold selfLZK
    fun_prop
  · apply self_pair_integrable a ha
    unfold selfLZK
    fun_prop

end HarmonicMap
