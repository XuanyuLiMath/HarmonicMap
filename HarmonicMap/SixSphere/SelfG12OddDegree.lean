module

public import HarmonicMap.Defs.Harmonics
import HarmonicMap.SixSphere.SelfG12OddCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The retained weight at one degree in (J7)

III.1.20, `main.tex` lines 8979–9015. After collecting the two terms
in the weighted mass, its coefficient is positive. Its upper bound
from (Q) therefore reduces the estimate to the zero-slice case.
-/

public section

namespace HarmonicMap

/-- The odd-degree comparison in terms of the mass and weighted mass.
The estimate also applies at zero mass. -/
theorem self_g_twelve_odd_degree {j : ℕ} (hj : 5 ≤ j) {q M : ℝ} (hq : 0 ≤ q)
    (hM : M ≤ 2 * (j : ℝ) / (2 * j + 7) * q) :
    let r := sphericalEigenvalue 6 j - 24
    (0.4 * sphericalEigenvalue 6 j + 2.1) * M ≤
      5.4 * q + (0.4 + 0.5166 - 0.10 - 0.400) * (r * q) +
        13 / 44 * (r * (0.44 * 0.84 * q - 1.02 * (q - M))) := by
  intro r
  have hj' : (5 : ℝ) ≤ j := by exact_mod_cast hj
  have he : sphericalEigenvalue 6 j = (j : ℝ) * (j + 5 : ℝ) := by
    unfold sphericalEigenvalue
    push_cast
    ring
  let B := 2 * (j : ℝ) / (2 * j + 7) * q
  have hc : 0 ≤ 0.4 * sphericalEigenvalue 6 j + 2.1 - 13 / 44 * 1.02 * r := by
    have he₀ : 0 ≤ sphericalEigenvalue 6 j := by rw [he]; positivity
    unfold r
    linarith only [he₀]
  suffices hb : (0.4 * sphericalEigenvalue 6 j + 2.1) * B ≤
      5.4 * q + (0.4 + 0.5166 - 0.10 - 0.400) * (r * q) +
        13 / 44 * (r * (0.44 * 0.84 * q - 1.02 * (q - B))) by
    linarith only [hb, mul_le_mul_of_nonneg_left (show M ≤ B from hM) hc]
  have hdiff : q - B = 7 / (2 * j + 7 : ℝ) * q := by
    unfold B
    field_simp
    ring
  have hrem : (0.4 * sphericalEigenvalue 6 j + 2.1) * B =
      5.4 * q + 0.4 * (r * q) - 1.4 * ((j : ℝ) - 3) * q := by
    unfold r B
    rw [he]
    field_simp
    ring
  have h := self_g_twelve_odd_weight hj' (θ := 0) (H := 0.5166) le_rfl le_rfl
  simp only [mul_zero, add_zero, ← he] at h
  rw [hdiff, hrem]
  unfold r
  linarith only [mul_le_mul_of_nonneg_right h hq]

end HarmonicMap
