module

public import HarmonicMap.SixSphere.SelfAdjacentRadial
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Radial integration with a varying multiplier

III.6B.3 of `main.tex`. For the six rows in (6A.3), D can
depend on the radius. Include it in the differentiated
product and apply the basic divergence formula with
constant weight.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Formula (6A.2) for two scalar entries and a general weighted derivative of d. -/
theorem self_lw_transfer (a : 𝔼) (ha : ‖a‖ = 1) {W D Q R c d F : ℝ → ℝ}
    (hW : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hQ : ContinuousOn Q (Icc (-1) 1)) (hR : ContinuousOn R (Icc (-1) 1))
    (hc : ContinuousOn c (Icc (-1) 1)) (hd : ContinuousOn d (Icc (-1) 1))
    (hF : ContinuousOn F (Icc (-1) 1))
    (dw : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t)
    (dq : ∀ t ∈ Ioo (-1) 1, HasDerivAt Q (R t / (1 - t ^ 2)) t)
    (dd : ∀ t ∈ Ioo (-1) 1, HasDerivAt d (F t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let e := fun t => c t - (1 - 7 * t ^ 2) * d t - t * F t
    (∫ t, (c t * W t + t * d t * D t) * Q t ∂ν) =
      ∫ t, W t * (e t * Q t - t * d t * R t) ∂ν := by
  intro ν e
  let f := fun t => d t * W t * Q t
  let g := fun t => (F t * W t + d t * D t) * Q t + d t * W t * R t
  have cf : ContinuousOn f (Icc (-1) 1) := (hd.mul hW).mul hQ
  have cg : ContinuousOn g (Icc (-1) 1) := by unfold g; fun_prop
  have df (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt f (g t / (1 - t ^ 2)) t := by
    refine (((dd t ht).mul (dw t ht)).mul (dq t ht)).congr_deriv ?_
    simp only [g, Pi.mul_apply]
    ring
  have iL : Integrable (fun t => (c t * W t + t * d t * D t) * Q t) ν :=
    self_pair_integrable a ha (by fun_prop)
  have iR : Integrable (fun t => W t * (e t * Q t - t * d t * R t)) ν :=
    self_pair_integrable a ha (by unfold e; fun_prop)
  apply sub_eq_zero.mp
  rw [← integral_sub iL iR]
  refine Eq.trans ?_ (self_adjacent_radial a ha cf cg df 1 0).2
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [e, f, g]
  ring

end HarmonicMap
