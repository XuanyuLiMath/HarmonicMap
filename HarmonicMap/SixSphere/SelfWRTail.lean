module

public import HarmonicMap.SixSphere.SelfZonalBasic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tail entries for the even and odd averages

III.4A.2–3, `main.tex` lines 13735–13805. In the tail the diagonal
entries decrease with M, and each upper recurrence entry is at most 1/2.
-/

public section

namespace HarmonicMap

private theorem wr_c_le (j : ℕ) : selfZonalC j ≤ 0.5 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [self_zonal_c_sq, div_le_iff₀ (by positivity)]
  linarith

/-- Diagonal lower bounds and off-diagonal upper bounds for both tail estimates. -/
theorem self_wr_tail (j : ℕ) (hj : 12 ≤ j) :
    let L := (j : ℝ) * (j + 5)
    let M := selfZonalM j
    let T := selfZonalT j
    let c := selfZonalC j * selfZonalC (j + 1)
    let A := (j : ℝ) * (j + 7)
    3.9557 * L - 62.631 ≤ 6.3536 * T + 0.7789 * L - 89.74 + 42.45 * M - 10 ∧
      |(6.3536 * A - 42.45) * c| ≤ 1.5884 * A ∧
      4.1951 * L - 50.921 ≤ 7.0376 * T + 0.6763 * L - 89.74 + 42.45 * M ∧
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → |(7.0376 * A - 42.45 - 28 * τ) * c| ≤ 1.7594 * A := by
  intro L M T c A
  have hj' : (12 : ℝ) ≤ j := by exact_mod_cast hj
  have hL : 204 ≤ L := by
    dsimp only [L]
    linarith only [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j : ℝ) + 17 by positivity)]
  have hA : 228 ≤ A := by
    dsimp only [A]
    linarith only [mul_nonneg (sub_nonneg.mpr hj') (show 0 ≤ (j : ℝ) + 19 by positivity)]
  have hc₀ : 0 ≤ c := mul_nonneg (self_zonal_c_pos j).le (self_zonal_c_pos (j + 1)).le
  have hc : c ≤ 0.25 := by
    exact (mul_le_mul (wr_c_le j) (wr_c_le (j + 1))
      (self_zonal_c_pos (j + 1)).le (by norm_num)).trans (by norm_num)
  have hm : M ≤ 0.5 := by
    have hsq (i : ℕ) := pow_le_pow_left₀ (self_zonal_c_pos i).le (wr_c_le i) 2
    change selfZonalLower j ^ 2 + selfZonalC j ^ 2 ≤ 0.5
    cases j with
    | zero => omega
    | succ i =>
      rw [selfZonalLower]
      linarith only [hsq i, hsq (i + 1)]
  have ht : T = L - 1 - (L - 7) * M := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : 0 ≤ 6.3536 * (L - 7) - 42.45 := by linarith only [hL]
    linarith only [ht, mul_le_mul_of_nonneg_left hm h]
  · have h : 0 ≤ 6.3536 * A - 42.45 := by linarith only [hA]
    rw [abs_of_nonneg (mul_nonneg h hc₀)]
    linarith only [mul_le_mul_of_nonneg_left hc h]
  · have h : 0 ≤ 7.0376 * (L - 7) - 42.45 := by linarith only [hL]
    linarith only [ht, mul_le_mul_of_nonneg_left hm h]
  · intro τ hτ hτ'
    have h : 0 ≤ 7.0376 * A - 42.45 - 28 * τ := by linarith only [hA, hτ']
    rw [abs_of_nonneg (mul_nonneg h hc₀)]
    linarith only [mul_le_mul_of_nonneg_left hc h, hτ]

end HarmonicMap
