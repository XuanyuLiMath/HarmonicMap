module

public import HarmonicMap.SixSphere.SelfMomentEightRates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The matrix terms in the leading moments

III.3E.4, `main.tex` lines 13355–13371. In each diagonal coordinate,
combine the terms involving M with the aligned part of B. Only the
remainder of B is charged against the quadratic spread.
-/

public section

namespace HarmonicMap

/-- Contribution of one diagonal coordinate to the absolute error in (M.8). -/
theorem self_moment_eight_spread (b v M B m k : ℝ) (hm : 0 ≤ m)
    (hk : 0.430 < k) (hk' : k < 0.455) (hM : |M| ≤ 1.30 * m)
    (hB : |B - k * M| ≤ 0.80 * m ^ 2) :
    let c := 7 * Real.sqrt (32 / 2079) / 16
    |0.34 * M * b ^ 2 + 1.5 * M * b * v - 16 * M * v ^ 2 - c * (6.3 * b + 144 * v) * B * b| ≤
      1.30 * m * (0.195 * b ^ 2 + 2.07 * |b * v| + 16 * v ^ 2) +
      0.80 * m ^ 2 * (0.343 * b ^ 2 + 7.83 * |b * v|) := by
  intro c
  obtain ⟨h₁, h₂, h₃, h₄⟩ := self_moment_eight_errors hk hk'
  let A := (0.34 - c * 6.3 * k) * b ^ 2 + (1.5 - c * 144 * k) * (b * v) - 16 * v ^ 2
  let R := 6.3 * c * b ^ 2 + 144 * c * (b * v)
  have he : 0.34 * M * b ^ 2 + 1.5 * M * b * v - 16 * M * v ^ 2 -
      c * (6.3 * b + 144 * v) * B * b = M * A - (B - k * M) * R := by
    unfold A R
    ring
  rw [he]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine mul_le_mul hM ?_ (abs_nonneg _) (by positivity)
    unfold A
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
      exact mul_le_mul_of_nonneg_right h₁ (sq_nonneg b)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)
    · exact (abs_of_nonneg (by positivity : 0 ≤ 16 * v ^ 2)).le
  · rw [abs_mul]
    refine mul_le_mul hB ?_ (abs_nonneg _) (by positivity)
    have hc : 0 ≤ c := by unfold c; positivity
    unfold R
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by positivity : 0 ≤ 6.3 * c * b ^ 2)]
      exact mul_le_mul_of_nonneg_right h₃ (sq_nonneg b)
    · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 144 * c)]
      exact mul_le_mul_of_nonneg_right h₄ (abs_nonneg _)

end HarmonicMap
