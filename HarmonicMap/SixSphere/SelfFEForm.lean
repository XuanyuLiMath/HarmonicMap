module

public import HarmonicMap.Defs.SelfFEForm
public import HarmonicMap.SixSphere.SelfFEPotential
public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Restoring the full strong potential

III.5C.1–2 of `main.tex`. At almost every height substitute the square root
of the squared radius. Both expressions extend continuously to the poles.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem fe_point {t : ℝ} (ht : 0 < 1 - t ^ 2) {c : ℝ} (hc : 6.3536 ≤ c) (D F : ℝ) :
    6.3536 * D ^ 2 + 1.14 * ((1 - t ^ 2) * D ^ 2) -
      96.55 * F ^ 2 + 45.53 * (F ^ 2 - (1 - t ^ 2) * F ^ 2) ≤ selfFEForm c t D F := by
  have hr : Real.sqrt (1 - t ^ 2) ≤ 1 :=
    Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  have h := self_fe_potential (Real.sqrt_nonneg _) hr
  dsimp only at h
  rw [Real.sq_sqrt ht.le, sub_sub_cancel] at h
  unfold selfFEForm selfFEPotential
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg D),
    mul_le_mul_of_nonneg_right h (sq_nonneg F)]

/-- The potential and kinetic terms are integrable in the signed height law. -/
theorem self_fe_integrable (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1)) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => selfFEForm c t (D t) (F t)) ν := by
  have h : Continuous selfFEPotential := by unfold selfFEPotential; fun_prop
  exact self_pair_integrable a ha (by unfold selfFEForm; fun_prop)

/-- The replacement in (5C.1) is valid for either the original or the reduced derivative weight. -/
theorem self_fe_form (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    {c : ℝ} (hc : 6.3536 ≤ c) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    6.3536 * (∫ t, D t ^ 2 ∂ν) + 1.14 * (∫ t, s t * D t ^ 2 ∂ν) -
      96.55 * (∫ t, F t ^ 2 ∂ν) + 45.53 * ((∫ t, F t ^ 2 ∂ν) - (∫ t, s t * F t ^ 2 ∂ν)) ≤
        ∫ t, selfFEForm c t (D t) (F t) ∂ν := by
  intro ν s
  have cs : Continuous s := continuous_const.sub (continuous_id.pow 2)
  have hi : Integrable (fun t => F t ^ 2) ν := self_pair_integrable a ha (hF.pow 2)
  have hj : Integrable (fun t => s t * F t ^ 2) ν :=
    self_pair_integrable a ha (cs.continuousOn.mul (hF.pow 2))
  have h₁ : Integrable (fun t => 6.3536 * D t ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  have h₂ : Integrable (fun t => 1.14 * (s t * D t ^ 2)) ν :=
    self_pair_integrable a ha (by fun_prop)
  have h₃ := hi.const_mul 96.55
  have h₄ := (hi.sub hj).const_mul 45.53
  have he := integral_sub (h₁.add h₂) h₃
  have hf := integral_add ((h₁.add h₂).sub h₃) h₄
  simp only [Pi.add_apply, Pi.sub_apply] at he hf h₄
  rw [← integral_sub hi hj, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul, ← integral_const_mul, ← integral_add h₁ h₂, ← he, ← hf]
  apply integral_mono_ae (((h₁.add h₂).sub h₃).add h₄) (self_fe_integrable a ha hF hD c)
  exact (self_angular_poles a ha).1.mono fun t ht => fe_point ht hc (D t) (F t)

end HarmonicMap
