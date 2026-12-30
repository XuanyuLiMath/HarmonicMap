module

public import HarmonicMap.SixSphere.SelfCylSpan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The three low radial polynomials

III.3B.3 and III.6A.1 of `main.tex`. The top power of the (DE5) polynomial
fixes its projection modulo lower degrees. The normalization is kept
symbolic for use with the square roots of the radial masses.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

private theorem hr_factor_atom (n : ℕ) (v : 𝓗) (z : ℝ) :
    selfCylAtom n 1 v z = (z ^ n * Real.sqrt (1 - z ^ 2)) • v := by
  by_cases hz : z ∈ Icc (-1 : ℝ) 1
  · rw [selfCylAtom, ite_eq_left hz, pow_one]
  have h : 1 - z ^ 2 ≤ 0 := le_of_not_gt fun h =>
    hz (abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp h).le))
  rw [selfCylAtom, ite_eq_right hz, Real.sqrt_eq_zero_of_nonpos h, mul_zero, zero_smul]

/-- The linear radial factor has no lower term. -/
theorem self_hr_factor_one (d : ℝ) (v : 𝓗) :
    (fun z : ℝ => (Real.sqrt (1 - z ^ 2) / d) • v) -
      selfCylAtom 0 1 (d⁻¹ • v) ∈ selfCylSpan 0 := by
  have he : (fun z : ℝ => (Real.sqrt (1 - z ^ 2) / d) • v) =
      selfCylAtom 0 1 (d⁻¹ • v) := by
    funext z
    rw [hr_factor_atom, pow_zero, one_mul, smul_smul, div_eq_mul_inv]
  rw [he, sub_self]
  exact Submodule.zero_mem _

/-- The cubic leaves only the first power of the radius. -/
theorem self_hr_factor_three (d : ℝ) (v : 𝓗) (hv : v ∈ sphericalHarmonic 5 1) :
    (fun z : ℝ => (Real.sqrt (1 - z ^ 2) * (z ^ 2 - 1 / 9) / d) • v) -
      selfCylAtom 2 1 (d⁻¹ • v) ∈ selfCylSpan 2 := by
  convert (selfCylSpan 2).smul_mem (-(1 / 9) / d)
    (self_cyl_span_atom (n := 0) (by decide : 0 + 1 ≤ 2) hv) using 1
  funext z
  rw [Pi.sub_apply, Pi.smul_apply, hr_factor_atom, hr_factor_atom, smul_smul,
    smul_smul, ← sub_smul]
  congr 1
  ring

/-- The quintic leaves a cubic and a linear term. -/
theorem self_hr_factor_five (d : ℝ) (v : 𝓗) (hv : v ∈ sphericalHarmonic 5 1) :
    (fun z : ℝ => (Real.sqrt (1 - z ^ 2) * (z ^ 4 - 6 / 13 * z ^ 2 + 3 / 143) / d) • v) -
      selfCylAtom 4 1 (d⁻¹ • v) ∈ selfCylSpan 4 := by
  have h₁ := (selfCylSpan 4).smul_mem (-(6 / 13) / d)
    (self_cyl_span_atom (n := 2) (by decide : 2 + 1 ≤ 4) hv)
  have h₂ := (selfCylSpan 4).smul_mem (3 / 143 / d)
    (self_cyl_span_atom (n := 0) (by decide : 0 + 1 ≤ 4) hv)
  convert (selfCylSpan 4).add_mem h₁ h₂ using 1
  funext z
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hr_factor_atom, smul_smul,
    ← sub_smul, ← add_smul]
  congr 1
  ring

end HarmonicMap
