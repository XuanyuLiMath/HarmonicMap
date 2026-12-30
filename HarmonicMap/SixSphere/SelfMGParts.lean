module

public import HarmonicMap.Defs.SelfMG
import HarmonicMap.SixSphere.SelfAdjacentRadial
import HarmonicMap.SixSphere.SelfLHRadius
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The radial derivative pairing with the third mode

III.6B.4 of `main.tex`, (ET2). Apply the radial divergence identity
to the radius times the profile with the affine weight from the third mode.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Transfer the derivative from the profile to the normalized third mode. -/
theorem self_mg_parts (a : 𝔼) (ha : ‖a‖ = 1) {W D : ℝ → ℝ}
    (hw : ContinuousOn W (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt W (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, D t * selfMGT t ∂ν) =
      ∫ t, W t * (r t * (-19 / 9 + 233 * t ^ 2 / 9 - 30 * (t ^ 2) ^ 2) /
        Real.sqrt (32 / 2079)) ∂ν := by
  intro ν r
  have cr : ContinuousOn r (Icc (-1) 1) := by unfold r; fun_prop
  have cg := cr.mul (hD.sub (continuousOn_id.mul hw))
  have h := (self_adjacent_radial a ha (cr.mul hw) cg (self_lh_radius a ha hw hD hd).1
    (19 / 9 / Real.sqrt (32 / 2079)) (-3 / Real.sqrt (32 / 2079))).2
  have iL : Integrable (fun t => D t * selfMGT t) ν :=
    self_pair_integrable a ha (by unfold selfMGT; fun_prop)
  have iR : Integrable (fun t => W t * (r t *
      (-19 / 9 + 233 * t ^ 2 / 9 - 30 * (t ^ 2) ^ 2) / Real.sqrt (32 / 2079))) ν :=
    self_pair_integrable a ha (by fun_prop)
  apply sub_eq_zero.mp
  rw [← integral_sub iL iR]
  refine Eq.trans ?_ h
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only [selfMGT, r, Pi.mul_apply, Pi.sub_apply, id]
  ring

end HarmonicMap
