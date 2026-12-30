module

public import Mathlib.Analysis.Real.Sqrt
import HarmonicMap.SixSphere.SelfXOPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Angular pairing costs from degree three onwards

III.4E.2, (AW3) in `main.tex`. Each pair uses the strong coefficient
in its own receiving space. From degree five onwards both strong
coefficients are bounded by nine.
-/

public section

namespace HarmonicMap

private theorem wh_cost {u q F A B : ℝ} (hq : 0 ≤ q) (hB : 0 < B)
    (hu : |u| ≤ Real.sqrt q * F) (h : q * F ^ 2 ≤ B * A) (a b : ℝ) :
    2 * |u| * a * b ≤ A * a ^ 2 + B * b ^ 2 := by
  have ht := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [mul_pow, Real.sq_sqrt hq] at ht
  have hs : (2 * |u|) ^ 2 ≤ 4 * B * (A * 1) := by
    linarith only [ht, h]
  linarith only [self_xo_complete hB hs b a]

private theorem wh_cost_high {N : ℝ} (hn : 5 ≤ N) :
    N / (2 * N + 4) * (2.14 * N + 13.12) ^ 2 ≤ 0.75 * N * (N + 4) * 9 ∧
    (N + 4) / (2 * N + 4) * (2.14 * N + 9.12) ^ 2 ≤ 0.75 * N * (N + 4) * 9 := by
  have hd : 0 < 2 * N + 4 := by linarith only [hn]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    have h : (2.14 * N + 13.12) ^ 2 ≤ 13.5 * (N + 2) * (N + 4) := by
      linarith only [hn, sq_nonneg (N - 5)]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ N by linarith only [hn])]
  · rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    have h : (2.14 * N + 9.12) ^ 2 ≤ 13.5 * N * (N + 2) := by
      linarith only [hn, sq_nonneg (N - 5)]
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ N + 4 by linarith only [hn])]

/-- Young bounds for the two receiving degrees in each row of (AW3). -/
theorem self_wh_costs (a b u v : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (|u| ≤ Real.sqrt (3 / 10) * 20.3 * Real.sqrt r →
      |v| ≤ Real.sqrt (7 / 10) * 15.54 →
      2 * |u| * a * b ≤ 4.42 * r * a ^ 2 + 28 * b ^ 2 ∧
      2 * |v| * a * b ≤ 12.1 * a ^ 2 + 14 * b ^ 2) ∧
    (|u| ≤ Real.sqrt (4 / 12) * 21.68 →
      |v| ≤ Real.sqrt (8 / 12) * 17.68 →
      2 * |u| * a * b ≤ 5.6 * a ^ 2 + 28 * b ^ 2 ∧
      2 * |v| * a * b ≤ 11.6 * a ^ 2 + 18 * b ^ 2) ∧
    ∀ n : ℕ, 5 ≤ n →
      |u| ≤ Real.sqrt ((n : ℝ) / (2 * n + 4)) * (2.14 * n + 13.12) →
      |v| ≤ Real.sqrt (((n : ℝ) + 4) / (2 * n + 4)) * (2.14 * n + 9.12) →
      2 * |u| * a * b ≤ 9 * a ^ 2 + 0.75 * n * (n + 4) * b ^ 2 ∧
      2 * |v| * a * b ≤ 9 * a ^ 2 + 0.75 * n * (n + 4) * b ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hu hv
    rw [mul_assoc] at hu
    refine ⟨wh_cost (by norm_num) (by norm_num) hu ?_ a b,
      wh_cost (by norm_num) (by norm_num) hv (by norm_num) a b⟩
    rw [mul_pow, Real.sq_sqrt hr]
    linarith only [hr]
  · intro hu hv
    exact ⟨wh_cost (by norm_num) (by norm_num) hu (by norm_num) a b,
      wh_cost (by norm_num) (by norm_num) hv (by norm_num) a b⟩
  · intro n hn hu hv
    have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₀ : (0 : ℝ) < n := by linarith only [hn']
    obtain ⟨h₁, h₂⟩ := wh_cost_high hn'
    exact ⟨wh_cost (by positivity) (by positivity) hu h₁ a b,
      wh_cost (by positivity) (by positivity) hv h₂ a b⟩

end HarmonicMap
