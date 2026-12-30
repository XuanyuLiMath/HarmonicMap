module

public import HarmonicMap.SixSphere.SelfAdjacentRadial
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# The derivative square for the zonal expansion

III.2D.3, `main.tex` lines 11662–11708, (2D.4). Integrating the
radial divergence of the squared profile with coefficient two
accounts for the cross term in the shifted derivative.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The signed height law gives the square completion for either parity. -/
theorem self_zonal_square (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    (∫ t, D t ^ 2 ∂ν) = (∫ t, (8 - 10 * s t) * f t ^ 2 ∂ν) +
      (∫ t, (D t - 2 * t * f t) ^ 2 ∂ν) := by
  intro ν s
  have cf : ContinuousOn (fun t => f t ^ 2) (Icc (-1) 1) := hf.pow 2
  have cD : ContinuousOn (fun t => 2 * f t * D t) (Icc (-1) 1) :=
    (continuousOn_const.mul hf).mul hD
  have hsq (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun z => f z ^ 2) (2 * f t * D t / (1 - t ^ 2)) t := by
    refine ((hd t ht).pow 2).congr_deriv ?_
    norm_num
    ring
  obtain ⟨hi, hz⟩ := self_adjacent_radial a ha cf cD hsq 2 0
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have iD : Integrable (fun t => D t ^ 2) ν := self_pair_integrable a ha (hD.pow 2)
  have iV : Integrable (fun t => (8 - 10 * s t) * f t ^ 2) ν :=
    self_pair_integrable a ha ((continuousOn_const.sub (continuousOn_const.mul cs)).mul cf)
  have iR : Integrable (fun t => (D t - 2 * t * f t) ^ 2) ν :=
    self_pair_integrable a ha ((hD.sub ((continuousOn_const.mul continuousOn_id).mul hf)).pow 2)
  rw [← integral_add iV iR, ← sub_zero (∫ t, D t ^ 2 ∂ν), ← hz, ← integral_sub iD hi]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun t => ?_
  dsimp only [s]
  ring

end HarmonicMap
