module

public import HarmonicMap.Defs.SelfWRFour
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The weak square in the rotation

III.4G.4 of `main.tex`. Pair the two heights in (AE) to identify
the mixed mean and the signed difference of the variances.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Recover the weak square in (AE) from the mean and variance terms. -/
theorem self_ws_square (a : 𝔼) (ha : ‖a‖ = 1) {y V : ℝ → ℝ}
    (hy : ContinuousOn y (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1)) (β Y α : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let U := fun z => (V z - V (-z)) / 4
    let B := fun z : ℝ => selfWRFourB β Y (z ^ 2)
    let D := fun z : ℝ => selfWRSixD β Y (z ^ 2)
    let f := fun z => (y z + y (-z)) / 2
    let O := fun z => (y z - y (-z)) / 2
    (∫ z, (α * z * B z - D z) * (V z + y z ^ 2) ∂ν) =
      2 * α * (∫ z, z * B z * (f z * O z) ∂ν) + 2 * α * (∫ z, z * B z * U z ∂ν) -
        (∫ z, D z * y z ^ 2 ∂ν) - ∫ z, D z * V z ∂ν := by
  intro ν U B D f O
  have hn : MapsTo (fun z : ℝ => -z) (Icc (-1) 1) (Icc (-1) 1) :=
    fun _ hz => ⟨neg_le_neg hz.2, neg_le.mp hz.1⟩
  have hy' := hy.comp' continuous_neg.continuousOn hn
  have hv' := hv.comp' continuous_neg.continuousOn hn
  have cb : Continuous B := by unfold B selfWRFourB; fun_prop
  have cd : Continuous D := by unfold D selfWRSixD; fun_prop
  let T := fun z => α * z * B z * (V z + y z ^ 2)
  have it : Integrable T ν := self_pair_integrable a ha (by unfold T; fun_prop)
  have ir : MeasurePreserving (fun z : ℝ => -z) ν ν := self_angular_reflect a
  have ineg : Integrable (fun z => T (-z)) ν := ir.integrable_comp_of_integrable it
  have ie : (∫ z, T (-z) ∂ν) = ∫ z, T z ∂ν :=
    ir.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding T
  have ip : Integrable (fun z => z * B z * (f z * O z)) ν :=
    self_pair_integrable a ha (by unfold f O; fun_prop)
  have iq : Integrable (fun z => z * B z * U z) ν :=
    self_pair_integrable a ha (by unfold U; fun_prop)
  have ieq : (∫ z, T z ∂ν) =
      2 * α * (∫ z, z * B z * (f z * O z) ∂ν) + 2 * α * (∫ z, z * B z * U z ∂ν) := by
    rw [← mul_add, ← integral_add ip iq, ← integral_const_mul]
    refine (self_pair_mean it ineg rfl ie (ae_of_all _ fun z => ?_)).2.symm
    simp only [T, B, U, f, O, neg_sq]
    ring
  have iy : Integrable (fun z => D z * y z ^ 2) ν :=
    self_pair_integrable a ha (cd.continuousOn.mul (hy.pow 2))
  have iv : Integrable (fun z => D z * V z) ν := self_pair_integrable a ha (cd.continuousOn.mul hv)
  rw [← ieq, ← integral_sub it iy, ← integral_sub
    (show Integrable (fun z => T z - D z * y z ^ 2) ν from it.sub iy) iv]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold T
  ring

end HarmonicMap
