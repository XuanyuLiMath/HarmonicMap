module

public import HarmonicMap.SixSphere.SelfXOIntegrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Affine height tests on the odd average

III.4D.2–3 of `main.tex`. The first moment of the odd average
vanishes. Each affine function of squared height therefore contributes
only its slope times the cubic pairing.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Test the odd average against height times an affine function of its square. -/
theorem self_xo_odd_pairing (a : 𝔼) (ha : ‖a‖ = 1) {V : ℝ → 𝔽}
    (hv : ContinuousOn V (Icc (-1) 1)) (j : 𝔽) (c d : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := ∫ z, (z * (z ^ 2 - 3 / 7)) • V z ∂ν
    (∫ z, z • V z ∂ν) = 0 →
    (∫ z, (c * z ^ 2 + d) * z * ⟪V z, j⟫ ∂ν) = c * ⟪H, j⟫ := by
  intro ν H hz
  have iH : Integrable (fun z => (z * (z ^ 2 - 3 / 7)) • V z) ν :=
    self_xo_integrable a ha (by fun_prop)
  have iV : Integrable (fun z => z • V z) ν :=
    self_xo_integrable a ha (continuousOn_id.smul hv)
  let x := fun z => z * (z ^ 2 - 3 / 7) * ⟪V z, j⟫
  let y := fun z => z * ⟪V z, j⟫
  have ix : Integrable x ν := self_pair_integrable a ha (by unfold x; fun_prop)
  have iy : Integrable y ν := self_pair_integrable a ha (by unfold y; fun_prop)
  have ex : (∫ z, x z ∂ν) = ⟪H, j⟫ := by
    unfold H
    rw [real_inner_comm j, ← integral_inner iH]
    simp only [x, real_inner_smul_left, real_inner_comm _ j]
  have ey : (∫ z, y z ∂ν) = 0 := by
    have h := integral_inner (𝕜 := ℝ) iV j
    rw [hz, inner_zero_right] at h
    simpa only [y, real_inner_smul_left, real_inner_comm _ j] using h
  have he (z : ℝ) : (c * z ^ 2 + d) * z * ⟪V z, j⟫ =
      c * x z + (3 / 7 * c + d) * y z := by unfold x y; ring
  simp_rw [he]
  rw [integral_add (ix.const_mul _) (iy.const_mul _), integral_const_mul,
    integral_const_mul, ex, ey, mul_zero, add_zero]

end HarmonicMap
