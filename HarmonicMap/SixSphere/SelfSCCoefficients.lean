module

public import HarmonicMap.SixSphere.SelfG16Moment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Rational comparison for the affine test

III.5C.3 of `main.tex`. These are the coefficients remaining after
subtracting (SC3), before its mixed norm loss.
-/

public section

namespace HarmonicMap

/-- The endpoint tests for the last quadratic in (SC3). -/
theorem self_sc_coefficients {M : ℝ} (hl : 0.92038 ≤ M) (hu : M ≤ 0.9204) :
    let A := (-455859566072249299 / 2536934400000000) + 8002407501969 / 40960000000 * M
    let B := 4005031298936347 / 1921920000000 - 37108505103273 / 16384000000 * M
    let C := (-59520870353529 / 9856000000) + 1075399093281 / 163840000 * M
    0.125 < A ∧ |B| < 0.77 ∧ 2 < C := by
  intro A B C
  rw [abs_lt]
  unfold A B C
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩ <;> linarith only [hl, hu]

/-- Positivity at the mean radius, with both signs of the inner product. -/
theorem self_sc_positive {X Z V : ℝ} (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hz : |Z| ≤ 0.125 * X + 2 * V) :
    let M := 75 * Real.pi / 256
    let A := (-455859566072249299 / 2536934400000000) + 8002407501969 / 40960000000 * M
    let B := 4005031298936347 / 1921920000000 - 37108505103273 / 16384000000 * M
    let C := (-59520870353529 / 9856000000) + 1075399093281 / 163840000 * M
    0 ≤ A * X + B * Z + C * V := by
  intro M A B C
  obtain ⟨hl, hu⟩ := self_radial_reference_bounds
  obtain ⟨ha, hb, hc⟩ := self_sc_coefficients hl.le hu.le
  have h : |B * Z| ≤ 0.125 * X + 2 * V := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb.le.trans (by norm_num))).trans hz
  have he : 0.125 * X ≤ A * X := mul_le_mul_of_nonneg_right ha.le hx
  have hf : 2 * V ≤ C * V := mul_le_mul_of_nonneg_right hc.le hv
  linarith only [(abs_le.mp h).1, he, hf]

end HarmonicMap
