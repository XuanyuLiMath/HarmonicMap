module

public import HarmonicMap.SixSphere.SelfOHIBP
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Removing the height mode in the trace row

III.5E.3 of `main.tex`. The terms with a factor of height do
not see the value of a divided difference at zero.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Integration by parts on the residual and the height after centering. -/
theorem self_oh_centered (a : 𝔼) (ha : ‖a‖ = 1) {f F : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hF : ContinuousOn F (Icc (-1) 1))
    (hf₀ : f 0 = 0) (df : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (F t / (1 - t ^ 2)) t)
    {Q D : ℝ → ℝ} (hQ : ContinuousOn Q (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (dQ : ∀ t ∈ Ioo (-1) 1, HasDerivAt Q (D t / (1 - t ^ 2)) t) (c : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let R := fun t => f t - c * t
    let K := fun t => F t - s t * dslope f 0 t
    let V := fun t => (6 - 9 * s t) * Q t - t * D t
    let U := fun t => 2 * t * Q t * K t * R t - V t * R t ^ 2
    let W := fun t => t ^ 2 * Q t * K t - V t * R t * t
    Integrable U ν ∧ (∫ t, U t ∂ν) = 0 ∧ Integrable W ν ∧ (∫ t, W t ∂ν) = 0 := by
  intro ν s R K V U W
  let X := fun t => F t - c * s t
  let T := fun t : ℝ => t
  let KR := fun t => X t - s t * dslope R 0 t
  let KT := fun t => s t - s t * dslope T 0 t
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have cR : ContinuousOn R (Icc (-1) 1) := hf.sub (continuousOn_const.mul continuousOn_id)
  have cX : ContinuousOn X (Icc (-1) 1) := hF.sub (continuousOn_const.mul cs)
  have hR₀ : R 0 = 0 := by simp [R, hf₀]
  have dT (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt T (s t / (1 - t ^ 2)) t := by
    have hp : 0 < 1 - t ^ 2 := by
      linarith only [mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr ht.1)]
    rw [show s t / (1 - t ^ 2) = 1 from div_self hp.ne']
    exact hasDerivAt_id' t
  have dR (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt R (X t / (1 - t ^ 2)) t := by
    refine ((df t ht).sub ((dT t ht).const_mul c)).congr_deriv ?_
    unfold X
    ring
  have eK (t : ℝ) : t * KR t = t * K t := by
    have ef : t * dslope f 0 t = f t := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hf₀ t
    have er : t * dslope R 0 t = f t - c * t := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero hR₀ t
    unfold KR X K
    linear_combination s t * ef - s t * er
  have eT (t : ℝ) : t * KT t = 0 := by
    have h : t * dslope T 0 t = t := by
      simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope_of_zero (show T 0 = 0 by rfl) t
    unfold KT
    linear_combination -s t * h
  obtain ⟨i₁, i₂, h₁⟩ := self_oh_ibp a ha cR cR hQ cX cX hD hR₀ hR₀ dR dR dQ
  obtain ⟨i₃, i₄, h₂⟩ := self_oh_ibp a ha cR (show ContinuousOn T _ from continuousOn_id)
    hQ cX cs hD hR₀ rfl dR dT dQ
  have eU : U = fun t => t * Q t * (KR t * R t + R t * KR t) - V t * R t * R t := by
    funext t
    unfold U
    linear_combination -2 * Q t * R t * eK t
  have eW : W = fun t => t * Q t * (KR t * t + R t * KT t) - V t * R t * t := by
    funext t
    unfold W
    linear_combination -Q t * t * eK t - Q t * R t * eT t
  rw [eU, eW]
  refine ⟨i₁.sub i₂, ?_, i₃.sub i₄, ?_⟩
  · exact (integral_sub i₁ i₂).trans (sub_eq_zero.mpr h₁)
  · exact (integral_sub i₃ i₄).trans (sub_eq_zero.mpr h₂)

end HarmonicMap
