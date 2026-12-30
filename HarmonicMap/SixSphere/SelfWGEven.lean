module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two even alternatives in the weak comparison

III.4G.2, (WH17) of `main.tex`, lines 16146–16178. Complete
the square in the projected mass after reducing the denominator
and reserving the discounted linear cost.
-/

public section

namespace HarmonicMap

private theorem wg_even_square (X Y L p t R N K : ℝ) (hy : 0 < Y) (ht : 0 < t)
    (hN : 0 < N) (h : 0 ≤ t * (R * N - K) - N * (X - L * t) ^ 2 / (4 * Y)) :
    (X * p - Y * p ^ 2) / t - L * p ≤ R - K / N := by
  have hq : (X * p - Y * p ^ 2) - t * L * p ≤ (X - L * t) ^ 2 / (4 * Y) := by
    apply (le_div_iff₀ (by linarith only [hy] : 0 < 4 * Y)).mpr
    linarith only [sq_nonneg (X - L * t - 2 * Y * p)]
  have hb := mul_le_mul_of_nonneg_left hq hN.le
  rw [← mul_div_assoc] at hb
  rw [sub_le_iff_le_add, div_le_iff₀ ht]
  apply le_of_mul_le_mul_right _ hN
  rw [mul_right_comm _ t N, add_mul, sub_mul R, div_mul_cancel₀ _ hN.ne']
  linarith only [hb, h]

/-- The two polynomial certificates in (WH17) control the even maximum in (WH13). -/
theorem self_wg_even (X Y L k a C u s p P N K : ℝ) (hy : 0 < Y) (hl : 0 ≤ L)
    (hu : 0 ≤ u) (hs : u ≤ s) (hp : 0 ≤ p) (h : p ≤ P) (hk : k * u ≤ 5.5 * P)
    (hn : 0 ≤ X * p - Y * p ^ 2) (hN : 0 < N)
    (h₃ : 0 ≤ (C - 2 + (a + L * k / 5.5) * u) * N - K)
    (h₄ : 0 ≤ (1 + u) * ((C + a * u) * N - K) - N * (X - 0.999 * L * (1 + u)) ^ 2 / (4 * Y)) :
    max 2 ((X * p - Y * p ^ 2) / (1 + s)) - L * P + (K / N - a * u) ≤ C := by
  rw [← le_sub_iff_add_le, sub_le_iff_le_add]
  refine max_le ?_ ?_
  · have hb := (div_le_iff₀ hN).mpr (sub_nonneg.mp h₃)
    have hc : L * k / 5.5 * u ≤ L * P := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_left hk hl]
    linarith only [hb, hc]
  · have ht : 0 < 1 + u := by linarith only [hu]
    apply (div_le_div_of_nonneg_left hn ht (add_le_add_right hs 1)).trans
    have hb := wg_even_square X Y (0.999 * L) p (1 + u) (C + a * u) N K hy ht hN h₄
    linarith only [hb, mul_le_mul_of_nonneg_left h hl, mul_nonneg hl hp]

end HarmonicMap
