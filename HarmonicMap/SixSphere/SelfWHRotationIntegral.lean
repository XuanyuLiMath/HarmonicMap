module

public import HarmonicMap.SixSphere.SelfWHRotation
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integrated rotation cost on the higher weak degrees

III.4E.2, `main.tex` lines 15297–15303. Reflection in signed height
turns the difference of masses into a single mass paired against
the odd coefficient. The pointwise rotation estimate then applies.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The rotation and scalar costs are bounded by 13 plus the charge from (XY1). -/
theorem self_wh_rotation_integral (a : 𝔼) (ha : ‖a‖ = 1) {M : ℝ → ℝ}
    (hm : ContinuousOn M (Icc (-1) 1)) (hn : ∀ z, 0 ≤ M z) (b Y α : ℝ)
    (hR : selfWRSixR b Y ≤ 1 - 1.63 * α ^ 2) (hl : α ^ 2 ≤ 0.10) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let D := fun z : ℝ => selfWRSixD b Y (z ^ 2)
    let C := fun z : ℝ => selfWRFourC b Y (z ^ 2)
    (∫ z, (D z + 2.625 + 2.15) * M z - 2 * α * z * C z * ((M z - M (-z)) / 4) ∂ν) ≤
      (13 + 2.15) * (∫ z, M z ∂ν) := by
  intro ν D C
  let T := fun z => α * z * C z * M z
  let G := fun z => 2 * α * z * C z * ((M z - M (-z)) / 4)
  have cD : Continuous D := by unfold D selfWRSixD; fun_prop
  have cC : Continuous C := by unfold C selfWRFourC selfWRFourB; fun_prop
  have iB : Integrable (fun z => (D z + 2.625 + 2.15) * M z) ν :=
    self_pair_integrable a ha (by fun_prop)
  have iT : Integrable T ν := self_pair_integrable a ha (by unfold T; fun_prop)
  have hν : MeasurePreserving (fun z : ℝ => -z) ν ν := self_angular_reflect a
  have ir : Integrable (fun z => T (-z)) ν := hν.integrable_comp_of_integrable iT
  have ht : (∫ z, T (-z) ∂ν) = ∫ z, T z ∂ν :=
    hν.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding T
  have he : ∀ᵐ z ∂ν, 2 * G z = T z + T (-z) := by
    refine ae_of_all _ fun z => ?_
    simp only [G, T, C, neg_sq]
    ring
  obtain ⟨iG, hG⟩ := self_pair_mean iT ir rfl ht he
  rw [integral_sub iB iG, hG, ← integral_sub iB iT, ← integral_const_mul]
  apply integral_mono_ae (iB.sub iT) ((self_pair_integrable a ha hm).const_mul _)
  filter_upwards [(self_angular_poles a ha).1] with z hz
  have h := (self_wh_rotation b Y α z hR hl (sub_pos.mp hz).le).2.2 1 1
  change (D z + 2.625 + 2.15) * M z - α * z * C z * M z ≤ (13 + 2.15) * M z
  rw [← sub_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hn z)
  unfold D C
  linarith only [h]

end HarmonicMap
