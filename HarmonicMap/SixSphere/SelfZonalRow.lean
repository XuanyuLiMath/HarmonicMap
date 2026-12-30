module

public import HarmonicMap.SixSphere.SelfZonalBasic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rows of the zonal derivative form

III.2D.3, `main.tex` lines 11727–11770. The two adjacent coefficients of
the weighted derivative combine to give the three entries in (2D.5).
The lower entry vanishes when its index would be negative.
-/

public section

namespace HarmonicMap

private theorem zonal_row_diagonal (j : ℕ) :
    selfZonalT (j + 1) = ((j : ℝ) + 1) ^ 2 * selfZonalC (j + 1) ^ 2 +
      ((j : ℝ) + 6) ^ 2 * selfZonalC j ^ 2 := by
  simp only [selfZonalT, selfZonalM, selfZonalLower, self_zonal_c_sq]
  push_cast
  rw [show 2 * ((j : ℝ) + 1) + 5 = 2 * j + 7 by ring,
    show 2 * ((j : ℝ) + 1) + 7 = 2 * j + 9 by ring]
  field_simp
  ring

private theorem zonal_row_lower (j : ℕ) :
    selfZonalU (j - 1) = ((j : ℝ) - 1) * (j + 6) * selfZonalLower j * selfZonalC j := by
  cases j with
  | zero => simp [selfZonalLower, selfZonalU]
  | succ j =>
    rw [Nat.succ_sub_one, selfZonalU, selfZonalLower]
    push_cast
    ring

/-- The row combination in (2D.5) as a weighted difference of adjacent
derivative coefficients. -/
theorem self_zonal_row (F D : ℕ → ℝ)
    (hD : ∀ i, D i = ((i : ℝ) + 6) * selfZonalC i * F (i + 1) +
      (1 - (i : ℝ)) * selfZonalLower i * F (i - 1)) (j : ℕ) :
    selfZonalRow F (j + 1) = -((j : ℝ) + 1) * selfZonalC (j + 1) * D (j + 2) +
      ((j : ℝ) + 6) * selfZonalC j * D j := by
  rw [selfZonalRow, zonal_row_diagonal, show j + 1 - 2 = j - 1 by omega, zonal_row_lower,
    selfZonalU, hD, hD, selfZonalLower, show j + 2 - 1 = j + 1 by omega]
  push_cast
  ring

/-- The five low-degree entries used in the zonal expansion. -/
theorem self_zonal_table :
    selfZonalM 2 = 31 / 77 ∧ selfZonalT 2 = 112 / 11 ∧ selfZonalT 4 = 240 / 11 ∧
    selfZonalC 2 ^ 2 * selfZonalC 3 ^ 2 = 224 / 4719 ∧
    selfZonalC 4 ^ 2 * selfZonalC 5 ^ 2 = 12 / 221 := by
  norm_num [selfZonalM, selfZonalT, show selfZonalLower 2 = selfZonalC 1 by rfl,
    show selfZonalLower 4 = selfZonalC 3 by rfl, self_zonal_c_sq]

end HarmonicMap
