module

public import HarmonicMap.SixSphere.SelfOCVariance
import HarmonicMap.SixSphere.SelfXOIntegrable
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The centered pairing on the odd radial projection

III.5D.3 of `main.tex`. The vanishing first moment allows subtraction
of the multiplier mean. The square completion then uses its variance.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem oc_centered_point {s : ℝ} (hs : 0 < s) (t u : ℝ) (v d : 𝔽) :
    |2 * u * (2 * t) * ⟪v, d⟫| ≤
      2.86 / 7 * (s * ‖v‖ ^ 2) + (7 / 2.86 * ‖d‖ ^ 2) * (4 * t ^ 2 / s * u ^ 2) := by
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v d) (abs_nonneg _)).trans ?_
  have he : |2 * u * (2 * t)| ^ 2 =
      4 * (2.86 / 7 * s) * (7 / 2.86 * (4 * t ^ 2 / s * u ^ 2)) := by
    rw [sq_abs]
    field_simp
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 2.86 / 7 * s by positivity)
  linarith only [sq_nonneg (2 * (2.86 / 7 * s) * ‖v‖ - |2 * u * (2 * t)| * ‖d‖),
    congrArg (· * ‖d‖ ^ 2) he]

/-- The projection onto twice the height divided by the radius costs 2.86/7. -/
theorem self_oc_centered (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → 𝔽}
    (hf : ContinuousOn F (Icc (-1) 1)) (d : 𝔽) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let T := fun t => Real.sqrt 5 / 12 * r t * (60.3075 - 6.477 * s t - 0.2805 * s t ^ 2)
    (∫ t, t • F t ∂ν) = 0 →
      |2 * (∫ t, T t * (2 * t) * ⟪F t, d⟫ ∂ν)| ≤
        2.86 / 7 * (∫ t, s t * ‖F t‖ ^ 2 ∂ν) + 7 * ‖d‖ ^ 2 := by
  intro ν s r T hz
  let m := ∫ t, 4 * t ^ 2 / s t * T t ∂ν
  let V := fun t => 4 * t ^ 2 / s t * (T t - m) ^ 2
  let P := fun t => 2 * (T t - m) * (2 * t) * ⟪F t, d⟫
  have cT : Continuous T := by unfold T r s; fun_prop
  have iF : Integrable (fun t => t • F t) ν :=
    self_xo_integrable a ha (continuousOn_id.smul hf)
  have iP : Integrable P ν := self_pair_integrable a ha (by unfold P; fun_prop)
  have iS : Integrable (fun t => s t * ‖F t‖ ^ 2) ν :=
    self_pair_integrable a ha (by unfold s; fun_prop)
  obtain ⟨iV, hV⟩ : Integrable V ν ∧ (∫ t, V t ∂ν) ≤ 2.86 := self_oc_variance a ha
  have he : 2 * (∫ t, T t * (2 * t) * ⟪F t, d⟫ ∂ν) = ∫ t, P t ∂ν := by
    have hp (t : ℝ) : 2 * (T t * (2 * t) * ⟪F t, d⟫) =
        P t + 4 * m * ⟪d, t • F t⟫ := by
      rw [real_inner_smul_right, real_inner_comm (F t) d]
      unfold P
      ring
    rw [← integral_const_mul]
    simp_rw [hp]
    rw [integral_add iP ((iF.const_inner d).const_mul _), integral_const_mul,
      integral_inner iF, hz, inner_zero_right, mul_zero, add_zero]
  rw [he]
  have iq := iS.const_mul (2.86 / 7)
  have iv := iV.const_mul (7 / 2.86 * ‖d‖ ^ 2)
  have hb : (∫ t, |P t| ∂ν) ≤ ∫ t, 2.86 / 7 * (s t * ‖F t‖ ^ 2) +
      (7 / 2.86 * ‖d‖ ^ 2) * V t ∂ν := by
    refine integral_mono_ae iP.abs (iq.add iv) ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    exact oc_centered_point ht t (T t - m) (F t) d
  refine abs_integral_le_integral_abs.trans (hb.trans ?_)
  rw [integral_add iq iv, integral_const_mul, integral_const_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hV
    (show 0 ≤ 7 / 2.86 * ‖d‖ ^ 2 by positivity)).trans_eq (by ring))

end HarmonicMap
