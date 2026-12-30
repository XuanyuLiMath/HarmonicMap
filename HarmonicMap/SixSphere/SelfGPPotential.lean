module

public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Splitting the strong trace potential

III.4A.5–6, `main.tex` lines 13935–13970 and 14042–14047.
The trace cost from (WH19) and the positive weight of the two
functionals account for the full difference between (4A.4) and (GP2).
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem gp_radius {x r : ℝ} (hr : r ^ 2 = 1 - x) (hr' : 0 ≤ r) :
    x * (42.7562 / (1 + r)) = 42.7562 * (1 - r) := by
  rw [← mul_div_assoc, div_eq_iff (by positivity : (1 + r) ≠ 0)]
  linarith only [hr]

/-- The exact residual potential after reserving the two trace functionals. -/
theorem self_gp_potential (a : 𝔼) (ha : ‖a‖ = 1) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (-1) 1)) (p l : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let d := (37 - 10 * p) * l
    let T := fun z => 50.2 + 13.5 * (1 - z ^ 2) - r z * (39.6812 - 9.8865 * z ^ 2) -
      3.075 * r z + 0.684 * (1 - p ^ 2) * r z
    let C := fun z => 20.3558 + 0.684 * (1 - p ^ 2) * r z - d +
      z ^ 2 * (42.7562 / (1 + r z) - 28.20 + 9.8865 * r z)
    (∫ z, T z * h z ^ 2 ∂ν) = (∫ z, C z * h z ^ 2 ∂ν) +
      d * (∫ z, h z ^ 2 ∂ν) + 14.7 * (∫ z, (z ^ 2 + 1 / 25) * h z ^ 2 ∂ν) := by
  intro ν r d T C
  have hc : Continuous (fun z => 42.7562 / (1 + r z)) :=
    continuous_const.div (by unfold r; fun_prop) (fun z => by unfold r; positivity)
  have cr : Continuous r := by unfold r; fun_prop
  have hC : Continuous C := by
    have ce : Continuous (fun z : ℝ => 42.7562 / (1 + r z) - 28.20 + 9.8865 * r z) :=
      (hc.sub continuous_const).add (continuous_const.mul cr)
    exact ((continuous_const.add (continuous_const.mul cr)).sub continuous_const).add
      ((continuous_id.pow 2).mul ce)
  have iC : Integrable (fun z => C z * h z ^ 2) ν :=
    self_pair_integrable a ha (hC.continuousOn.mul (hh.pow 2))
  have id' : Integrable (fun z => d * h z ^ 2) ν := self_pair_integrable a ha (by fun_prop)
  have iw : Integrable (fun z => 14.7 * ((z ^ 2 + 1 / 25) * h z ^ 2)) ν :=
    self_pair_integrable a ha (by fun_prop)
  have hi := integral_add (iC.add id') iw
  simp only [Pi.add_apply] at hi
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add iC id', ← hi]
  refine integral_congr_ae ?_
  filter_upwards [(self_angular_poles a ha).1] with z hz
  have hR : z ^ 2 * (42.7562 / (1 + r z)) = 42.7562 * (1 - r z) :=
    gp_radius (Real.sq_sqrt hz.le) (Real.sqrt_nonneg _)
  have he : T z = C z + d + 14.7 * (z ^ 2 + 1 / 25) := by
    unfold T C
    linarith only [hR]
  rw [he]
  ring

end HarmonicMap
