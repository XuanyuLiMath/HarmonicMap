module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Uniform bounds for the linear terms of the moment estimate

III.3E.7, `main.tex` lines 13564–13570. Use (M.3) to bound the source
in (M.6), then estimate the two square roots in (M.11) before (M.12).
-/

public section

namespace HarmonicMap

/-- The affine majorants for F₂ and F₄ used in (M.12). -/
theorem self_moment_twelve_rate {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.232)
    (hd : 10 < 16.70 - 20.1 * m - 37.7 * m ^ 2) :
    let h := Real.sqrt (0.708 + 5.50 * m + 114.24 * m ^ 2) /
      (16.70 - 20.1 * m - 37.7 * m ^ 2)
    0.069 + m * Real.sqrt ((13.73 + 1.26 * m + 8.25 * h) ^ 2 / 12 +
      (8.54 + 16.8 * m + 80 * h) ^ 2 / 168) ≤ 0.069 + 5.47 * m ∧
    0.268 + 8.21 * m * Real.sqrt (0.264 ^ 2 + h ^ 2) ≤ 0.268 + 3.2 * m := by
  intro h
  have hd₀ : 0 < 16.70 - 20.1 * m - 37.7 * m ^ 2 := lt_trans (by norm_num) hd
  have hh₀ : 0 ≤ h := div_nonneg (Real.sqrt_nonneg _) hd₀.le
  have hh : h ≤ 0.286 := by
    have hn : Real.sqrt (0.708 + 5.50 * m + 114.24 * m ^ 2) ≤ 2.86 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      linarith only [hm', pow_le_pow_left₀ hm hm' 2]
    exact (div_le_iff₀ hd₀).mpr (by linarith only [hn, hd])
  constructor
  · have ha : 13.73 + 1.26 * m + 8.25 * h ≤ 13.73 + 1.26 * 0.232 + 8.25 * 0.286 := by
      linarith only [hm', hh]
    have hb : 8.54 + 16.8 * m + 80 * h ≤ 8.54 + 16.8 * 0.232 + 80 * 0.286 := by
      linarith only [hm', hh]
    rw [mul_comm 5.47]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hm)
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    linarith only [pow_le_pow_left₀ (by positivity) ha 2, pow_le_pow_left₀ (by positivity) hb 2]
  · have hf : Real.sqrt (0.264 ^ 2 + h ^ 2) ≤ 3.2 / 8.21 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      linarith only [pow_le_pow_left₀ hh₀ hh 2]
    linarith only [mul_le_mul_of_nonneg_left hf hm]

end HarmonicMap
