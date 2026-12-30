module

public import HarmonicMap.SixSphere.SelfWRIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The signed linear term of the weak mean

III.4G.4 of `main.tex`. Remove the mean form from (XY3a)
to recover the linear interaction in (4C.4).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Identify the difference between the radial density and the uncorrected form. -/
theorem self_ws_density (a : 𝔼) (ha : ‖a‖ = 1) {y D : ℝ → ℝ}
    (hy : ContinuousOn y (Icc (-1) 1)) (hd : ContinuousOn D (Icc (-1) 1)) (α : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    (∫ z, selfWRDensity α z (D z) (y z) ∂ν) = (∫ z, selfWRForm z (D z) (y z) ∂ν) +
      (-2) * α * (∫ z, r z * z * selfWRU (z ^ 2) * y z ∂ν) := by
  intro ν r
  have h := (self_wr_integrable a ha hy hd α).1
  have i : Integrable (fun z => r z * z * selfWRU (z ^ 2) * y z) ν :=
    self_pair_integrable a ha (by unfold r selfWRU; fun_prop)
  rw [← integral_const_mul, ← integral_add h (i.const_mul _)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  unfold selfWRDensity r
  ring

end HarmonicMap
