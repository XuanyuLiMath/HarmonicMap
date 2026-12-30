module

public import HarmonicMap.SixSphere.SelfMomentTwelveRate
import HarmonicMap.SixSphere.SelfMomentTwelveCost

/-!
# The uniform estimate in the spread

III.3E.7, `main.tex` lines 13564–13580. Apply the loss bound (M.12)
to the strong block of (M.10) with the rates from (M.11).
-/

public section

namespace HarmonicMap

/-- The strong block with the original linear coefficients costs at most R(m). -/
theorem self_moment_twelve {m Q W N : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.232)
    (hd : 10 < 16.70 - 20.1 * m - 37.7 * m ^ 2) (hQ : 0 ≤ Q) (hN : 0 ≤ N) :
    let h := Real.sqrt (0.708 + 5.50 * m + 114.24 * m ^ 2) /
      (16.70 - 20.1 * m - 37.7 * m ^ 2)
    let F₂ := 0.069 + m * Real.sqrt ((13.73 + 1.26 * m + 8.25 * h) ^ 2 / 12 +
      (8.54 + 16.8 * m + 80 * h) ^ 2 / 168)
    let F₄ := 0.268 + 8.21 * m * Real.sqrt (0.264 ^ 2 + h ^ 2)
    (-(0.008 + 0.112 * m + m ^ 2)) ≤ (23.4 - 51.1 * m) * Q ^ 2 + 10 * W ^ 2 +
      (16.1 + 6 * m) * N ^ 2 - 6.62 * Q * W - 8.21 * W * N -
      F₂ * Q - 0.367 * W - F₄ * N := by
  intro h F₂ F₄
  have hr : F₂ ≤ 0.069 + 5.47 * m ∧ F₄ ≤ 0.268 + 3.2 * m :=
    self_moment_twelve_rate hm hm' hd
  refine (self_moment_twelve_cost (W := W) hm hm' hQ hN).trans ?_
  exact sub_le_sub (sub_le_sub (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hr.1 hQ))
    le_rfl) (mul_le_mul_of_nonneg_right hr.2 hN)

end HarmonicMap
