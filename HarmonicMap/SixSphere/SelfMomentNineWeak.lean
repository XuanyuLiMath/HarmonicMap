module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The weak block and the even angular part of the strong cubic

III.3E.5, `main.tex` lines 13411–13442. After the bounds in (M.9),
reserve 2.93 for the weak cubic and use the zonal reserve from
(M.2). The weak first harmonic costs at most 0.023 times its mass.
-/

public section

namespace HarmonicMap

/-- The weak block, including the pairing with the weak first harmonic. -/
theorem self_moment_nine_weak (Q N W b H m l : ℝ) (hm : m ≤ 0.232) (hl : 0 ≤ l) :
    -(0.023 * l) ≤ 2 * Q ^ 2 + 2 * N ^ 2 + 6 * (1 - m) * W ^ 2 + 0.038 * b ^ 2 +
      (6.72 - 2) * H ^ 2 - 2.48 * Q * W - 2.59 * N * W - 0.662 * b * W -
      0.648 * Real.sqrt l * H := by
  have hw : 2.93 * W ^ 2 ≤ 2 * Q ^ 2 + 2 * N ^ 2 + 6 * (1 - m) * W ^ 2 -
      2.48 * Q * W - 2.59 * N * W := by
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg W), sq_nonneg W,
      sq_nonneg (4 * Q - 2.48 * W), sq_nonneg (4 * N - 2.59 * W)]
  have hb : 0.662 * b * W ≤ 0.038 * b ^ 2 + 2.93 * W ^ 2 := by
    linarith only [sq_nonneg (0.076 * b - 0.662 * W), sq_nonneg W]
  have hh : 0.648 * Real.sqrt l * H ≤ (6.72 - 2) * H ^ 2 + 0.023 * l := by
    linarith only [sq_nonneg (9.44 * H - 0.648 * Real.sqrt l), Real.sq_sqrt hl, hl]
  linarith only [hw, hb, hh]

/-- The even angular degrees of the strong cubic and their neighboring modes. -/
theorem self_moment_nine_even (Q W N : ℝ) :
    0 ≤ 6.72 * Q ^ 2 + 10 * W ^ 2 + 16.1 * N ^ 2 - 6.62 * Q * W - 8.21 * W * N := by
  linarith only [sq_nonneg (13.44 * Q - 6.62 * W),
    sq_nonneg (32.2 * N - 8.21 * W), sq_nonneg W]

end HarmonicMap
