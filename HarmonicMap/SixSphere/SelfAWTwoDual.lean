module

public import HarmonicMap.Defs.SelfAW
public import HarmonicMap.SixSphere.SelfWRFourDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dual costs of the two rotation eigenvalues for angular degree two

III.4C.3 of `main.tex`. The weak moment budget is diagonal in b
and μ. For the second dual polynomial, bound the terms of degree
at least two in part by x, using x² ≤ x.
-/

public section

namespace HarmonicMap

/-- Pointwise costs of C at rotation eigenvalues −1 and 7. -/
theorem self_aw_two_dual (b Y x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    selfAWC (-1) b Y x ^ 2 ≤ (190 - 170 * x + 70 * x ^ 2) * selfWRSixR b Y ∧
      selfAWC 7 b Y x ^ 2 ≤ (84 + 98 * x + 91 * x ^ 2) * selfWRSixR b Y := by
  let μ := Y / 10 - 0.2 * b
  have hc : selfAWC (-1) b Y x = (-5777 / 350 + 2243 / 140 * x + 3 / 32 * x ^ 2) * b +
      (-99233 / 700 + 5927 / 280 * x + 3 / 16 * x ^ 2) * μ := by
    dsimp only [selfAWC, selfWRSixA, μ]
    ring
  have hd : selfAWC 7 b Y x = (4499 / 350 + 2579 / 140 * x + 3 / 32 * x ^ 2) * b +
      (-58129 / 700 + 7271 / 280 * x + 3 / 16 * x ^ 2) * μ := by
    dsimp only [selfAWC, selfWRSixA, μ]
    ring
  rw [hc, hd]
  have hs := sub_nonneg.mpr hx'
  constructor <;> apply self_wr_dual <;> ring_nf <;>
    linarith only [hx, sq_nonneg x, mul_nonneg hx hs,
      mul_nonneg (sq_nonneg x) hs, mul_nonneg (pow_nonneg hx 3) hs]

/-- The axial multipliers are bounded by their endpoint values. -/
theorem self_aw_two_axial (α z : ℝ) (hz : z ^ 2 ≤ 1) :
    (α * z * selfAWU (-1) (z ^ 2)) ^ 2 ≤ 826 * α ^ 2 * z ^ 2 ∧
      (α * z * selfAWU 7 (z ^ 2)) ^ 2 ≤ 855 * α ^ 2 * z ^ 2 := by
  have ha : selfAWU (-1) (z ^ 2) ^ 2 ≤ 826 := by
    have h : selfAWU (-1) (z ^ 2) ≤ 234633 / 8200 := by
      dsimp only [selfAWU, selfWRU]
      linarith only [hz]
    have hn : 0 ≤ selfAWU (-1) (z ^ 2) := by
      dsimp only [selfAWU, selfWRU]
      linarith only [sq_nonneg z]
    exact (pow_le_pow_left₀ hn h 2).trans (by norm_num)
  have he : selfAWU 7 (z ^ 2) ^ 2 ≤ 855 := by
    have h : selfAWU 7 (z ^ 2) ≤ 239529 / 8200 := by
      dsimp only [selfAWU, selfWRU]
      linarith only [hz]
    have hn : 0 ≤ selfAWU 7 (z ^ 2) := by
      dsimp only [selfAWU, selfWRU]
      linarith only [sq_nonneg z]
    exact (pow_le_pow_left₀ hn h 2).trans (by norm_num)
  constructor
  · linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (α * z))]
  · linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (α * z))]

end HarmonicMap
