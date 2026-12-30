module

public import HarmonicMap.SixSphere.SelfWRIntegrable
import HarmonicMap.SixSphere.SelfSignedLaw
import Mathlib.Tactic.Ring

/-!
# Parity splitting for the weak radial form

III.4A.1, `main.tex` lines 13618–13643. The mixed quadratic terms
and the linear term with the even profile are odd in signed height.
The weighted derivative of the even profile has odd parity.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem wr_odd_integral_zero (a : 𝔼) (ha : ‖a‖ = 1) (g : ℝ → ℝ)
    (hg : ∀ t, g (-t) = -g t) :
    (∫ t, g t ∂(μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))) = 0 := by
  rw [self_signed_law a ha, self_signed_density]
  refine mul_eq_zero_of_right _ (CharZero.eq_neg_self_iff.mp ?_)
  let G := fun t : ℝ => (1 - t ^ 2) ^ 2 * g t
  calc
    (∫ t in (-1 : ℝ)..1, G t) = ∫ t in (-1 : ℝ)..1, G (-t) := by
      rw [intervalIntegral.integral_comp_neg G, neg_neg]
    _ = ∫ t in (-1 : ℝ)..1, -G t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      unfold G
      rw [neg_sq, hg, mul_neg]
    _ = _ := intervalIntegral.integral_neg

/-- Separate the even radial energy and the odd density with its linear term. -/
theorem self_wr_split (a : 𝔼) (ha : ‖a‖ = 1) {y D : ℝ → ℝ}
    (hy : ContinuousOn y (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1)) (α : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let f := fun t => (y t + y (-t)) / 2
    let O := fun t => (y t - y (-t)) / 2
    let P := fun t => (D t - D (-t)) / 2
    let Q := fun t => (D t + D (-t)) / 2
    (∫ t, selfWRDensity α t (D t) (y t) ∂ν) =
      (∫ t, selfWRForm t (P t) (f t) ∂ν) + ∫ t, selfWRDensity α t (Q t) (O t) ∂ν := by
  intro ν f O P Q
  have hm : MapsTo (fun t : ℝ => -t) (Icc (-1) 1) (Icc (-1) 1) := by
    intro t ht
    exact ⟨neg_le_neg ht.2, by simpa only [neg_neg] using neg_le_neg ht.1⟩
  have hy' := hy.comp' continuous_neg.continuousOn hm
  have hD' := hD.comp' continuous_neg.continuousOn hm
  have hf : ContinuousOn f (Icc (-1) 1) := (hy.add hy').div_const 2
  have ho : ContinuousOn O (Icc (-1) 1) := (hy.sub hy').div_const 2
  have hp : ContinuousOn P (Icc (-1) 1) := (hD.sub hD').div_const 2
  have hq : ContinuousOn Q (Icc (-1) 1) := (hD.add hD').div_const 2
  have i₀ := (self_wr_integrable a ha hy hD α).2
  have i₁ := (self_wr_integrable a ha hf hp α).1
  have i₂ := (self_wr_integrable a ha ho hq α).2
  have i : Integrable (fun t => selfWRForm t (P t) (f t) + selfWRDensity α t (Q t) (O t)) ν :=
    i₁.add i₂
  rw [← integral_add i₁ i₂, ← sub_eq_zero, ← integral_sub i₀ i]
  refine wr_odd_integral_zero a ha _ fun t => ?_
  have hv : selfWRPotential (-t) = selfWRPotential t := by
    simp only [selfWRPotential, neg_sq]
  simp only [f, O, P, Q, neg_neg, selfWRDensity, selfWRForm, neg_sq, hv]
  ring

end HarmonicMap
