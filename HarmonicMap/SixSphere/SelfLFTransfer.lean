module

public import HarmonicMap.SixSphere.SelfAdjacentRadial
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Weighted derivative transfer for the linear comparison

III.6A.3 of `main.tex`, (6A.2). Applying the radial divergence
identity to the product transfers the derivative to the other
factor and adjusts the coefficient of the undifferentiated term.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Transfer the radial derivative with a multiplier affine in squared height. -/
theorem self_lf_transfer (a : 𝔼) (ha : ‖a‖ = 1) (l m : ℝ) {W D Q R c : ℝ → ℝ}
    (hW : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hQ : ContinuousOn Q (Icc (-1) 1)) (hR : ContinuousOn R (Icc (-1) 1))
    (hc : ContinuousOn c (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t)
    (hr : ∀ t ∈ Ioo (-1) 1, HasDerivAt Q (R t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let d := fun t : ℝ => l + m * t ^ 2
    let e := fun t => c t - (1 - 7 * t ^ 2) * d t - 2 * t ^ 2 * (1 - t ^ 2) * m
    (∫ t, (c t * W t + t * d t * D t) * Q t ∂ν) =
      ∫ t, W t * (e t * Q t - t * d t * R t) ∂ν := by
  intro ν d e
  let f := fun t => W t * Q t
  let g := fun t => D t * Q t + W t * R t
  have cf : ContinuousOn f (Icc (-1) 1) := hW.mul hQ
  have cg : ContinuousOn g (Icc (-1) 1) := (hD.mul hQ).add (hW.mul hR)
  have df (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt f (g t / (1 - t ^ 2)) t := by
    refine ((hd t ht).mul (hr t ht)).congr_deriv ?_
    unfold g
    ring
  have iL : Integrable (fun t => (c t * W t + t * d t * D t) * Q t) ν :=
    self_pair_integrable a ha (by unfold d; fun_prop)
  have iR : Integrable (fun t => W t * (e t * Q t - t * d t * R t)) ν :=
    self_pair_integrable a ha (by unfold e d; fun_prop)
  apply sub_eq_zero.mp
  rw [← integral_sub iL iR]
  refine Eq.trans ?_ (self_adjacent_radial a ha cf cg df l m).2
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [e, d, f, g]
  ring

end HarmonicMap
