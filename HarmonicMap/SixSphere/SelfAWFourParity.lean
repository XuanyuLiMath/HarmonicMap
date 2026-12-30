module

public import HarmonicMap.Defs.SelfWRSix
public import HarmonicMap.Defs.SelfWRWeight
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularReflect
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Parity of the angular means in the mixed rotation

III.4A.1, III.4B.1 and III.4C.2, `main.tex` lines 13635–13653 and (4C.4).
Reflect the two angular means together to retain the mixed term H f
alongside the odd term in the radial density.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Resolve the product of angular means into the even and odd radial profiles. -/
theorem self_aw_four_parity (a : 𝔼) (ha : ‖a‖ = 1) {g y : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1)) (β Y α : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let A := fun z : ℝ => selfWRSixA β Y (z ^ 2)
    let U := fun z : ℝ => selfWRU (z ^ 2)
    let f := fun z => (y z + y (-z)) / 2
    let O := fun z => (y z - y (-z)) / 2
    let H := fun z => (g (-z) - g z) / 2
    let Hₑ := fun z => 1 - (g z + g (-z)) / 2
    (∫ z, 2 * r z * ((A z - α * z * U z) * (g z * y z)) ∂ν) =
      ∫ z, 2 * r z * A z * ((1 - Hₑ z) * f z - H z * O z) - 2 * α * r z * z * U z * O z +
        2 * α * r z * z * U z * (Hₑ z * O z + H z * f z) ∂ν := by
  intro ν r A U f O H Hₑ
  let T := fun z => 2 * r z * ((A z - α * z * U z) * (g z * y z))
  let G := fun z => 2 * r z * A z * ((1 - Hₑ z) * f z - H z * O z) -
    2 * α * r z * z * U z * O z + 2 * α * r z * z * U z * (Hₑ z * O z + H z * f z)
  have hA : Continuous A := by unfold A selfWRSixA; fun_prop
  have hU : Continuous U := by unfold U selfWRU; fun_prop
  have it : Integrable T ν := self_pair_integrable a ha (by unfold T r; fun_prop)
  have hν : MeasurePreserving (fun z : ℝ => -z) ν ν := self_angular_reflect a
  have ir : Integrable (fun z => T (-z)) ν := hν.integrable_comp_of_integrable it
  have ht : (∫ z, T (-z) ∂ν) = ∫ z, T z ∂ν :=
    hν.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding T
  refine (self_pair_mean (H := G) it ir rfl ht ?_).2.symm
  refine ae_of_all _ fun z => ?_
  simp only [G, T, r, A, U, Hₑ, H, O, f, neg_sq]
  ring

end HarmonicMap
