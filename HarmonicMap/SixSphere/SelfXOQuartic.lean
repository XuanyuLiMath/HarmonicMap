module

public import HarmonicMap.SixSphere.SelfEvenProjection
public import HarmonicMap.SixSphere.SelfEvenDual
public import HarmonicMap.SixSphere.SelfXOHq
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The quartic functional of the weighted remainder

III.4D.3 of `main.tex`. Apply the weighted dual inequality of
III.2D.2 after removing the two affine coefficients of the test.
Only the leading coefficient remains.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Pairing a continuous profile minus its weighted projection with a quartic. -/
theorem self_xo_quartic (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (A B C : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let m := ∫ t, f t ∂ν
    let b := 14 * ∫ t, (t ^ 2 - 1 / 7) * f t ∂ν
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) * b
    let h := fun t : ℝ => A + B * t ^ 2 + C * t ^ 4
    (∫ t, h t * (f t - P t) ∂ν) ^ 2 ≤
      C ^ 2 * (8 / 21 * (2 / 231)) * ∫ t, s t * (f t - P t) ^ 2 ∂ν := by
  intro ν s m b P h
  let c := A - C / 21
  let d := B + 2 / 3 * C
  let H := fun t => 8 / 21 * ((s t)⁻¹ - 5 / 4) - (t ^ 2 - 1 / 7)
  have hc : ContinuousOn h (Icc (-1) 1) := by unfold h; fun_prop
  have hg := self_even_projection a ha hf
  have hd := self_even_dual a ha hc c d hg.1 hg.2.1 hg.2.2.1
  have hh := self_xo_hq a ha
  have he : (∫ t, (h t - c - d * t ^ 2) ^ 2 / s t ∂ν) = C ^ 2 * (8 / 21 * (2 / 231)) := by
    rw [← show (∫ t, s t * H t ^ 2 ∂ν) = 8 / 21 * (2 / 231) from hh.2.1,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [(self_angular_poles a ha).1, hh.2.2] with t ht hq
    have hs : 0 < s t := ht
    have hp : h t - c - d * t ^ 2 = C * (s t * H t) := by
      rw [show s t * H t = t ^ 4 - 2 / 3 * t ^ 2 + 1 / 21 from hq]
      unfold h c d
      ring
    rw [hp]
    field_simp
  rw [← he]
  exact hd

end HarmonicMap
