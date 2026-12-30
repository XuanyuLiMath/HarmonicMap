module

public import HarmonicMap.SixSphere.SelfAdjacentRadial
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Squared norm of a radial column

III.6B.1 of `main.tex`, (EV1). Applying (6A.2) to the coefficient
times the squared profile removes the mixed derivative term.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The scalar column norm in (EV1), including the derivative of the coefficient. -/
theorem self_lf_square (a : 𝔼) (ha : ‖a‖ = 1) (l m : ℝ) {W D c C : ℝ → ℝ}
    (hW : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hc : ContinuousOn c (Icc (-1) 1)) (hC : ContinuousOn C (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t)
    (hdc : ∀ t ∈ Ioo (-1) 1, HasDerivAt c (C t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let d := fun t : ℝ => l + m * t ^ 2
    let e := fun t => c t - (1 - 7 * t ^ 2) * d t - 2 * t ^ 2 * (1 - t ^ 2) * m
    (∫ t, (c t * W t + t * d t * D t) ^ 2 ∂ν) =
      ∫ t, (c t * e t - t * d t * C t) * W t ^ 2 + t ^ 2 * d t ^ 2 * D t ^ 2 ∂ν := by
  intro ν d e
  let f := fun t => c t * W t ^ 2
  let g := fun t => C t * W t ^ 2 + 2 * c t * W t * D t
  have cf : ContinuousOn f (Icc (-1) 1) := hc.mul (hW.pow 2)
  have cg : ContinuousOn g (Icc (-1) 1) := by unfold g; fun_prop
  have df (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt f (g t / (1 - t ^ 2)) t := by
    refine ((hdc t ht).mul ((hd t ht).pow 2)).congr_deriv ?_
    unfold g
    norm_num
    ring
  have iL : Integrable (fun t => (c t * W t + t * d t * D t) ^ 2) ν :=
    self_pair_integrable a ha (by unfold d; fun_prop)
  have iR : Integrable (fun t => (c t * e t - t * d t * C t) * W t ^ 2 +
      t ^ 2 * d t ^ 2 * D t ^ 2) ν := self_pair_integrable a ha (by unfold e d; fun_prop)
  apply sub_eq_zero.mp
  rw [← integral_sub iL iR]
  refine Eq.trans ?_ (self_adjacent_radial a ha cf cg df l m).2
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [e, d, f, g]
  ring

end HarmonicMap
