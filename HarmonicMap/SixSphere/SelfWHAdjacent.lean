module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The costs of adjacent weak degrees

III.4E.2, `main.tex` lines 15313–15333. Split each high interaction
equally, then use the available cost at four to bound the pair with
three. The final pair retains the parity-dependent denominator of (WH2).
-/

public section

namespace HarmonicMap

private theorem wh_adjacent_young {k u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hk : k ^ 2 ≤ 4 * u * v) (a b : ℝ) :
    k * a * b ≤ u * a ^ 2 + v * b ^ 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (a * b)),
    sq_nonneg (u * a ^ 2 - v * b ^ 2)]

/-- Equal charges at both ends of each adjacent pair starting at four. -/
theorem self_wh_adjacent {J σ : ℝ} (hs : 0 ≤ σ) (hj : J ^ 2 ≤ 84.2 ^ 2 * σ) (a b : ℝ) :
    (1 / 2) * J * a * b ≤ 21.05 * Real.sqrt σ * (a ^ 2 + b ^ 2) := by
  rw [mul_add]
  refine wh_adjacent_young (by positivity) (by positivity) ?_ a b
  linarith only [hj, Real.sq_sqrt hs]

/-- Two charges fit above four, and the single charge at four leaves 18 + 21σ. -/
theorem self_wh_adjacent_budget {σ : ℝ} (hs : 0 ≤ σ) :
    2 * 21.05 * Real.sqrt σ ≤ 45 + 34 * σ ∧
    21.05 * Real.sqrt σ ≤ 9.5 + 13 * σ := by
  have h : 21.05 * Real.sqrt σ ≤ 9.5 + 13 * σ := by
    linarith only [sq_nonneg (Real.sqrt σ - 0.82), Real.sq_sqrt hs, Real.sqrt_nonneg σ]
  exact ⟨by linarith only [h, hs], h⟩

/-- The pair of degrees three and four uses the remaining cost at four. -/
theorem self_wh_adjacent_three {J σ : ℝ} (hs : 0 ≤ σ) (hj : J ^ 2 ≤ 84.2 ^ 2 * σ)
    (a b : ℝ) :
    Real.sqrt (7 / 30) * J * a * b ≤
      (4.5 + 6.5 * σ) * a ^ 2 + (18 + 21 * σ) * b ^ 2 := by
  refine wh_adjacent_young (by positivity) (by positivity) ?_ a b
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  linarith only [hj, hs, sq_nonneg (σ - 0.75)]

/-- The two parity choices in (WH2) correspond to c = 7.5 and c = 29.5. -/
theorem self_wh_adjacent_two {σ c : ℝ} (hs : 0 ≤ σ) (hc : 0 ≤ c) (J a b : ℝ) :
    Real.sqrt (9 / 40) * J * a * b ≤
      0.05625 * J ^ 2 / (12.35 + c * σ) * a ^ 2 + (12.35 + c * σ) * b ^ 2 := by
  have hd : 0 < 12.35 + c * σ := by positivity
  refine wh_adjacent_young (by positivity) hd.le ?_ a b
  rw [mul_pow, Real.sq_sqrt (by norm_num), mul_assoc, div_mul_cancel₀ _ hd.ne']
  linarith only

end HarmonicMap
