module

public import HarmonicMap.SixSphere.SelfXYCapHeight
public import HarmonicMap.SixSphere.SelfXYCapIntegral
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The unweighted trace deficit

III.4C.1, `main.tex` lines 14583–14591. Charge the deficit to
the radius moment, with the excess confined to the two polar caps.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem xy_cap_point (r x : ℝ) (hl : 0 ≤ x) (hu : x ≤ 2) :
    x ≤ (1 / 0.6) * (r * x) + 2 * max (1 - r / 0.6) 0 := by
  have hh := mul_le_mul (le_max_left (1 - r / 0.6) 0) hu hl (le_max_right _ _)
  calc
    _ = (1 / 0.6) * (r * x) + (1 - r / 0.6) * x := by ring
    _ ≤ _ := by rw [mul_comm 2]; exact add_le_add le_rfl hh

/-- The cap estimate for a signed-height profile with the matched weighted deficit. -/
theorem self_xy_cap (a : 𝔼) (ha : ‖a‖ = 1) {H : ℝ → ℝ} (hH : ContinuousOn H (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∀ᵐ t ∂ν, 0 ≤ H t ∧ H t ≤ 2) →
    (∫ t, r t * H t ∂ν) < 0.01865 →
    (∫ t, H t ∂ν) < 0.0364 := by
  intro ν r hh hm
  let C := fun t => 2 * max (1 - r t / 0.6) 0
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have hC : Continuous C :=
    continuous_const.mul ((continuous_const.sub (cr.div_const _)).max continuous_const)
  have iC : Integrable C ν := self_pair_integrable a ha hC.continuousOn
  have ih : Integrable H ν := self_pair_integrable a ha hH
  have iw : Integrable (fun t => r t * H t) ν := self_pair_integrable a ha (cr.continuousOn.mul hH)
  have hc : (∫ t, C t ∂ν) ≤ 15 / (4 * 0.8) * (0.6 ^ 6 / 42) := by
    have h := self_xy_cap_height a ha
    dsimp only at h
    rw [self_xy_cap_integral] at h
    exact h
  have hi : (∫ t, H t ∂ν) ≤ ∫ t, (1 / 0.6) * (r t * H t) + C t ∂ν := by
    refine integral_mono_ae ih ((iw.const_mul _).add iC) ?_
    filter_upwards [hh] with t ht
    exact xy_cap_point _ _ ht.1 ht.2
  rw [integral_add (iw.const_mul _) iC, integral_const_mul] at hi
  ring_nf at hc hi
  linarith only [hi, hc, hm]

end HarmonicMap
