module

public import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Squared norm of the fourth-degree height test

III.4A.4, `main.tex` lines 13850–13864. The angular direction is
unit, so the squared norm in (4A.3) uses the first four even moments
of the signed height.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The normalization constant d₄ of the degree-four projection in (4A.3). -/
theorem self_wh_fourth_norm (a : 𝔼) (ha : ‖a‖ = 1) :
    (∫ ξ, (1 - ⟪(ξ : 𝔼), a⟫ ^ 2) * ⟪(ξ : 𝔼), a⟫ ^ 2 *
      (⟪(ξ : 𝔼), a⟫ ^ 2 - 3 / 11) ^ 2 ∂μ) = 32 / 11011 := by
  let z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
  let ν := (μ).map z
  let g := fun t : ℝ => (1 - t ^ 2) * t ^ 2 * (t ^ 2 - 3 / 11) ^ 2
  have hz : AEMeasurable z μ := (continuous_subtype_val.inner continuous_const).aemeasurable
  have hg : Continuous g := by unfold g; fun_prop
  have hm (k : ℕ) : (∫ t, (t ^ 2) ^ k ∂ν) =
      15 / ((2 * (k : ℝ) + 1) * (2 * k + 3) * (2 * k + 5)) :=
    (self_even_moments a ha k).2.1
  have hi {f : ℝ → ℝ} (hf : Continuous f) : Integrable f ν :=
    self_pair_integrable a ha hf.continuousOn
  have he (t : ℝ) : g t = 9 / 121 * (t ^ 2) ^ 1 - 75 / 121 * (t ^ 2) ^ 2 +
      17 / 11 * (t ^ 2) ^ 3 - (t ^ 2) ^ 4 := by
    unfold g
    ring
  refine (integral_map hz hg.aestronglyMeasurable).symm.trans ?_
  change (∫ t, g t ∂ν) = _
  rw [integral_congr_ae (ae_of_all _ he),
    integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
    integral_add (hi (by fun_prop)) (hi (by fun_prop)),
    integral_sub (hi (by fun_prop)) (hi (by fun_prop))]
  simp only [integral_const_mul, hm]
  norm_num

end HarmonicMap
