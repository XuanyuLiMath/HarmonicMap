module

public import HarmonicMap.SixSphere.SelfGapRadius
import Mathlib.Tactic.NormNum

/-!
# The normalized first radial factor

III.3B.3 of `main.tex`, (DE5). The radius itself is the first
radial factor at angular degree one before normalization.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Unit norm and mean of the first radial factor in (DE5). -/
theorem self_hr_radial_one (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let d := Real.sqrt (6 / 7)
    let f := fun z => r z / d
    (∫ z, f z ^ 2 ∂ν) = 1 ∧ (∫ z, f z ∂ν) = (75 * Real.pi / 256) / d := by
  intro ν r d f
  have hm : (∫ z, r z ∂ν) = 75 * Real.pi / 256 := (self_gap_radius a ha).1
  have hs : (∫ z, r z ^ 2 ∂ν) = 6 / 7 := (self_gap_radius a ha).2.1
  have hd : d ^ 2 = 6 / 7 := Real.sq_sqrt (by norm_num)
  simp only [f, div_pow, integral_div, hm, hs, hd]
  norm_num

end HarmonicMap
