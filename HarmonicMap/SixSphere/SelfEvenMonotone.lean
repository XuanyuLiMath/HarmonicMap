module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Height comparison after eliminating the fourth projection

III.3C.2, `main.tex` lines 12470–12540. The bound from (SN1) controls
the change in the reciprocal term of (3C.1) as the height increases.
-/

public section

namespace HarmonicMap

/-- A uniform bound on the squared coefficient in the degree-two to four pairing. -/
theorem self_even_gamma {v D : ℝ} (hv : v ≤ 0.059049) (hd : D ≤ 3008) :
    63 * 4 * (4 - 1) / (2 * (2 * 4 + 3) * (2 * 4 + 5)) *
      (2 / 63 * D + (16 * (2 * 2 + 7) / 9) ^ 2 * (2 * v / 3)) ≤ 293 := by
  linarith only [hv, hd]

/-- Replacing the height by its upper endpoint gives a lower bound in (3C.1). -/
theorem self_even_monotone {H m n P : ℝ} (h₁ : 0.9045 ≤ H) (h₂ : H ≤ 0.995)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hp : P ≤ 293 * n) :
    9.8563 * n - P / (22.8 * 0.995 + 4.95 + 20.5 * m) ≤
      (8 + 1.9 * (10.927 - 10 * H)) * n - P / (22.8 * H + 4.95 + 20.5 * m) := by
  let K := fun t : ℝ => 22.8 * t + 4.95 + 20.5 * m
  have hA : 25 ≤ K H := by unfold K; linarith only [h₁, hm]
  have hB : 25 ≤ K 0.995 := by unfold K; linarith only [hm]
  have ha : 0 < K H := by linarith only [hA]
  have hb : 0 < K 0.995 := by linarith only [hB]
  have hprod := mul_le_mul hA hB (by norm_num) ha.le
  have hprice : 22.8 * P ≤ 19 * n * (K H * K 0.995) := by
    linarith only [hp, hn, mul_le_mul_of_nonneg_left hprod hn]
  have hdiff : P / K H - P / K 0.995 ≤ 19 * (0.995 - H) * n := by
    rw [div_sub_div _ _ ha.ne' hb.ne', div_le_iff₀ (mul_pos ha hb)]
    have h := mul_le_mul_of_nonneg_right hprice (sub_nonneg.mpr h₂)
    unfold K at h ⊢
    linarith only [h]
  unfold K at hdiff
  linarith only [hdiff]

end HarmonicMap
