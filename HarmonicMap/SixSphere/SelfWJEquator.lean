module

public import HarmonicMap.SixSphere.SelfWRPoint
public import HarmonicMap.SixSphere.SelfWRBessel
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfAngularReflect
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfRadialFive
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial gap for the odd part of angular degree two

III.4E.1, `main.tex` lines 15148–15153. The kinetic tangent bounds
the energy below by 7.2 times the squared weighted derivative.
The gap five at the equator then supplies the extra 36.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The weak radial energy controls 36 times the mass of the odd part. -/
theorem self_wj_equator (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    36 * (∫ t, ((f t - f (-t)) / 2) ^ 2 ∂ν) ≤ ∫ t, (selfWRBc + 1.14 * (1 - t ^ 2)) * D t ^ 2 +
      selfWRSigma * (D t ^ 2 / (1 - t ^ 2)) ∂ν := by
  intro ν
  let P := fun t => (f t - f 0) ^ 2
  have iP : Integrable P ν := self_pair_integrable a ha ((hf.sub continuousOn_const).pow 2)
  have hν : MeasurePreserving (fun t : ℝ => -t) ν ν := self_angular_reflect a
  have ir : Integrable (fun t => P (-t)) ν := hν.integrable_comp_of_integrable iP
  have hr : (∫ t, P (-t) ∂ν) = ∫ t, P t ∂ν :=
    hν.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding P
  let M := fun t => (P t + P (-t)) / 2
  obtain ⟨iM, hM⟩ := self_pair_mean (H := M) iP ir rfl hr
    (ae_of_all _ fun t => by unfold M; ring)
  have ho : (∫ t, ((f t - f (-t)) / 2) ^ 2 ∂ν) ≤ ∫ t, P t ∂ν := by
    rw [← hM]
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) iM
    refine ae_of_all _ fun t => ?_
    unfold M P
    linarith only [sq_nonneg (f t + f (-t) - 2 * f 0)]
  have hg : 5 * (∫ t, P t ∂ν) ≤ ∫ t, D t ^ 2 ∂ν := by
    unfold ν
    rw [self_signed_law a ha, self_signed_density, self_signed_density,
      mul_left_comm, ← intervalIntegral.integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    simpa only [P, mul_assoc] using self_radial_five hf hD hd
  have iD : Integrable (fun t => D t ^ 2) ν := self_pair_integrable a ha (hD.pow 2)
  have iB : Integrable (fun t => (selfWRBc + 1.14 * (1 - t ^ 2)) * D t ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  have iS := (self_wr_energy_integrable a ha hD).const_mul selfWRSigma
  refine le_trans (b := 7.2 * (∫ t, D t ^ 2 ∂ν)) (by linarith only [ho, hg]) ?_
  rw [← integral_const_mul]
  apply integral_mono_ae (iD.const_mul _) (iB.add iS)
  filter_upwards [(self_angular_poles a ha).1] with t ht
  have h : D t ^ 2 ≤ D t ^ 2 / (1 - t ^ 2) := by
    apply (le_div_iff₀ ht).mpr
    exact mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ (sq_nonneg t))
  dsimp only [Pi.add_apply]
  linarith only [self_wr_tangent ht (D t), h, sq_nonneg (D t)]

end HarmonicMap
