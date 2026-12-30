module

public import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfWRSixEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The weighted quartic test in the comparison of averages

III.4D.3, `main.tex` lines 14997–15012. The test multiplied by the
squared radius differs from the quartic by an affine function of
the squared height. Its weighted square uses a single reciprocal
moment in addition to the ordinary polynomial moments.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The weighted squared norm of Hq and the quartic it represents off the poles. -/
theorem self_xo_hq (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let H := fun t => 8 / 21 * ((s t)⁻¹ - 5 / 4) - (t ^ 2 - 1 / 7)
    Integrable (fun t => s t * H t ^ 2) ν ∧
      (∫ t, s t * H t ^ 2 ∂ν) = 8 / 21 * (2 / 231) ∧
      ∀ᵐ t ∂ν, s t * H t = t ^ 4 - 2 / 3 * t ^ 2 + 1 / 21 := by
  intro ν s H
  let P := fun t : ℝ => (-1 / 7) * (t ^ 2) ^ 0 + (-13 / 63) * (t ^ 2) ^ 1 +
    1 / 3 * (t ^ 2) ^ 2 + (-1) * (t ^ 2) ^ 3 + 0 * (t ^ 2) ^ 4
  let V := fun t : ℝ => (t ^ 2) ^ 0 / s t
  have iV : Integrable V ν := (self_even_moments a ha 0).1
  have iP : Integrable P ν := self_pair_integrable a ha (by unfold P; fun_prop)
  have he : (fun t => s t * H t ^ 2) =ᵐ[ν] fun t => 64 / 441 * V t + P t := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    dsimp only [H, s, V, P]
    field_simp
    ring
  refine ⟨((iV.const_mul (64 / 441)).add iP).congr he.symm, ?_, ?_⟩
  · have hv : (∫ t, V t ∂ν) = 5 / 4 := by
      have h := (self_even_moments a ha 0).2.2
      norm_num at h
      simpa only [V, s, pow_zero, one_div] using h
    rw [integral_congr_ae he, integral_add (iV.const_mul _) iP, integral_const_mul, hv]
    unfold P
    rw [self_wr_six_eval_4 a ha (-1 / 7) (-13 / 63) (1 / 3) (-1) 0]
    norm_num
  · filter_upwards [(self_angular_poles a ha).1] with t ht
    unfold H s
    field_simp
    ring

end HarmonicMap
