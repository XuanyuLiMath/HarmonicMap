module

public import HarmonicMap.Defs.LengthLaplace

/-!
# Elementary bounds on the reverse-Hölder constant

`main.tex` lines 3493–3531.  The reverse-Hölder constant `chiRatioBound m` is monotone in a lower
bound `B` for the Beta integral `lapB m`: if `B ≤ lapB m` and `7168/1225 ≤ (m-2)·R·B²`, then
`chiRatioBound m ≤ R`.  It is also nonnegative for `m ≥ 2`.
-/

open MeasureTheory Real

@[expose] public section

namespace HarmonicMap

/-- If `B` is a positive lower bound for `lapB m` and `7168/1225 ≤ (m-2)·R·B²`, then
`chiRatioBound m ≤ R`. -/
theorem chiRatioBound_le {m B R : ℝ} (hm : 2 < m) (hB : 0 < B) (hlapB : B ≤ lapB m)
    (hR : 7168 / 1225 ≤ (m - 2) * R * B ^ 2) : chiRatioBound m ≤ R := by
  have hm2 : 0 < m - 2 := by linarith
  have hlapBpos : 0 < lapB m := lt_of_lt_of_le hB hlapB
  have hden : 0 < (m - 2) * lapB m ^ 2 := by positivity
  have hBsq : B ^ 2 ≤ lapB m ^ 2 := by nlinarith [hlapB, hB]
  have hRpos : 0 ≤ R := by nlinarith [hR, mul_pos hm2 (pow_pos hB 2)]
  rw [chiRatioBound, div_le_iff₀ hden]
  have h1 : (m - 2) * R * B ^ 2 ≤ (m - 2) * R * lapB m ^ 2 :=
    mul_le_mul_of_nonneg_left hBsq (by positivity)
  calc 7168 / 1225 ≤ (m - 2) * R * B ^ 2 := hR
    _ ≤ (m - 2) * R * lapB m ^ 2 := h1
    _ = R * ((m - 2) * lapB m ^ 2) := by ring

/-- `chiRatioBound m ≥ 0` for `2 ≤ m`. -/
theorem chiRatioBound_nonneg {m : ℝ} (hm : 2 ≤ m) : 0 ≤ chiRatioBound m := by
  rw [chiRatioBound]
  exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _))

end HarmonicMap
