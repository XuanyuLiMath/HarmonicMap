module

public import HarmonicMap.SixSphere.SelfWRSixLow
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restoring the weighted low cost in (WR6)

III.4B.2, `main.tex` lines 14255–14266. The normalization is the
mean of W, and only the nonnegative potential D is enlarged.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem six_weighted_point (D A F W R c : ℝ) (hd : 0 ≤ D)
    (hr : 0 < R) (hr' : R ≤ 1) :
    R * (D * F ^ 2 + W * (A * F - c) ^ 2 / (14 * R)) ≤
      (D + W * A ^ 2 / 14) * F ^ 2 - c / 7 * (W * A * F) + c ^ 2 / 14 * W := by
  calc
    _ = R * (D * F ^ 2) + W * (A * F - c) ^ 2 / 14 := by
      field_simp
    _ ≤ D * F ^ 2 + W * (A * F - c) ^ 2 / 14 :=
      add_le_add (mul_le_of_le_one_left (by positivity) hr') le_rfl
    _ = _ := by ring

/-- The mean of the trace weight in the signed height law. -/
theorem self_wr_six_weight (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, selfWRSixW (t ^ 2) ∂ν) = 25 / 28 := by
  intro ν
  calc
    _ = ∫ t, 1 * (t ^ 2) ^ 0 + (-0.75) * (t ^ 2) ^ 1 + 0 * (t ^ 2) ^ 2 +
        0 * (t ^ 2) ^ 3 + 0 * (t ^ 2) ^ 4 ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      unfold selfWRSixW
      ring
    _ = _ := by rw [self_wr_six_eval_4 a ha 1 (-0.75) 0 0 0]; norm_num

/-- The low cost in (WR6) with the minimizing weighted mean. -/
theorem self_wr_six_weighted (a : 𝔼) (ha : ‖a‖ = 1) (b Y : ℝ)
    (hr : 0 < selfWRSixR b Y) (hr' : selfWRSixR b Y ≤ 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let F := fun t : ℝ => selfWRSixF b Y (t ^ 2)
    let W := fun t : ℝ => selfWRSixW (t ^ 2)
    let A := fun t : ℝ => selfWRSixA b Y (t ^ 2)
    let D := fun t : ℝ => selfWRSixD b Y (t ^ 2)
    let R := selfWRSixR b Y
    let C := ∫ t, W t * A t * F t ∂ν
    let c := C / (25 / 28)
    (∫ t, D t * F t ^ 2 + W t * (A t * F t - c) ^ 2 / (14 * R) ∂ν) ≤
      1.229 * b ^ 2 - 0.578 * b * Y + 0.504 * Y ^ 2 := by
  intro ν F W A D R C c
  have hF : Continuous F := by unfold F selfWRSixF; fun_prop
  have hW : Continuous W := by unfold W selfWRSixW; fun_prop
  have hA : Continuous A := by unfold A selfWRSixA; fun_prop
  have hD : Continuous D := by unfold D selfWRSixD; fun_prop
  let J := fun t => (D t + W t * A t ^ 2 / 14) * F t ^ 2
  let P := fun t => D t * F t ^ 2 + W t * (A t * F t - c) ^ 2 / (14 * R)
  let L := fun t => c / 7 * (W t * A t * F t)
  let U := fun t => c ^ 2 / 14 * W t
  have ij : Integrable J ν := self_pair_integrable a ha (by unfold J; fun_prop)
  have ip : Integrable P ν := self_pair_integrable a ha (by unfold P; fun_prop)
  have il : Integrable L ν := self_pair_integrable a ha (by unfold L; fun_prop)
  have iu : Integrable U ν := self_pair_integrable a ha (by unfold U; fun_prop)
  have h : (∫ t, J t ∂ν) - 0.08 * C ^ 2 ≤
      R * (1.229 * b ^ 2 - 0.578 * b * Y + 0.504 * Y ^ 2) := self_wr_six_low a ha b Y
  apply le_of_mul_le_mul_left _ hr
  change R * (∫ t, P t ∂ν) ≤ _
  calc
    _ = ∫ t, R * P t ∂ν := (integral_const_mul _ _).symm
    _ ≤ ∫ t, J t - L t + U t ∂ν := by
      apply integral_mono_ae (ip.const_mul R) ((ij.sub il).add iu)
      filter_upwards [(self_angular_poles a ha).1] with t ht
      have hd : 0 ≤ D t := by unfold D selfWRSixD; positivity
      exact six_weighted_point (D t) (A t) (F t) (W t) R c hd hr hr'
    _ = (∫ t, J t ∂ν) - 0.08 * C ^ 2 := by
      have he := integral_add (ij.sub il) iu
      simp only [Pi.sub_apply] at he
      rw [he, integral_sub ij il]
      have hl : (∫ t, L t ∂ν) = c / 7 * C := integral_const_mul _ _
      have hu : (∫ t, U t ∂ν) = c ^ 2 / 14 * (25 / 28) := by
        unfold U W
        rw [integral_const_mul, self_wr_six_weight a ha]
      rw [hl, hu]
      unfold c
      ring
    _ ≤ _ := h

end HarmonicMap
