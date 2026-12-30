module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfAKMoments
public import HarmonicMap.SixSphere.SelfGapRadius
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The constant part of the trace

III.5A.3 of `main.tex`. Use the exact integral of the potential. Bound the trace
mean from the same deficit that appears in (4A.4).
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Bounds on the constant trace and the cost of its square. -/
theorem self_ak_trace_cost (a : 𝔼) (ha : ‖a‖ = 1) {ε : ℝ} (hε : 0 ≤ ε)
    (hε' : ε ≤ 0.01865) {H : ℝ → ℝ} (cH : ContinuousOn H (Icc (-1) 1)) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let D := fun t => r t * (39.6812 - 9.8865 * (1 - r t ^ 2))
    let M := 75 * Real.pi / 256
    let h₀ := ε / M
    (∫ z, r z * H z ∂ρ) = 0 →
    0 ≤ h₀ ∧ h₀ ≤ 0.021 ∧ (∫ z, r z * (h₀ + H z) ∂ρ) = ε ∧
      Integrable (fun z => (D z + 0.684 * r z) * h₀ ^ 2) ρ ∧
      (∫ z, (D z + 0.684 * r z) * h₀ ^ 2 ∂ρ) ≤ 39.55 * ε ^ 2 / M := by
  intro ρ r D M h₀ hH
  have hM : 0 < M := by unfold M; positivity
  have hl : 0.01865 ≤ 0.021 * M := by unfold M; linarith only [Real.pi_gt_d6]
  have cr : Continuous r := (continuous_const.sub (continuous_id.pow 2)).sqrt
  have cd : Continuous D := by unfold D; fun_prop
  have ir : Integrable r ρ := self_pair_integrable a ha cr.continuousOn
  have id₀ : Integrable D ρ := self_pair_integrable a ha cd.continuousOn
  have ih : Integrable (fun z => r z * H z) ρ := self_pair_integrable a ha (cr.continuousOn.mul cH)
  have ic : Integrable (fun z => D z + 0.684 * r z) ρ := id₀.add (ir.const_mul _)
  have er : (∫ z, r z ∂ρ) = M := (self_gap_radius a ha).1
  have ed : (∫ z, D z ∂ρ) = 38.4453875 * M := (self_ak_moments a ha).2.1
  refine ⟨div_nonneg hε hM.le, (div_le_iff₀ hM).mpr (hε'.trans hl), ?_, ic.mul_const _, ?_⟩
  · simp_rw [mul_add]
    rw [integral_add (ir.mul_const h₀) ih, hH, add_zero, integral_mul_const, er]
    exact mul_div_cancel₀ _ hM.ne'
  · rw [integral_mul_const, integral_add id₀ (ir.const_mul _), integral_const_mul, er, ed]
    calc
      _ = (38.4453875 + 0.684) * ε ^ 2 / M := by
        unfold h₀
        field_simp
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) hM.le

end HarmonicMap
