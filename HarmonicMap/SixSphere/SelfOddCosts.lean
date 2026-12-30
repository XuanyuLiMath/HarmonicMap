module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Odd angular costs in the strong target

III.3B.3, `main.tex` lines 12261–12308. Keep the source and target
deviations separate in the angular-one diagonal of (RE6).
-/

public section

namespace HarmonicMap

/-- The mixed entry of (3B.1) uses weights four and 1.71. -/
theorem self_odd_mixed (m a b : ℝ) :
    2 * 2.61 * m * a * b ≤ 4 * m ^ 2 * a ^ 2 + 1.71 * b ^ 2 := by
  linarith only [sq_nonneg (2 * m * a - 1.305 * b), sq_nonneg b]

/-- Costs of (SN1) with the two degree-five reserves, the corresponding
diagonals in (RE6), and the available charges at degrees seven and five. -/
theorem self_odd_costs {m v δ ε : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hv : 0 ≤ v) (hv' : v < 0.059) (hd : |δ| < 0.587) (he : |ε| < 0.587) :
    let G := 63 * 5 * 4 / (2 * 13 * 15 : ℝ)
    let h := 16 * 13 / (9 : ℝ)
    let d := 15.36 - 12.9 * v
    let D := 16.70 - 20.1 * m - 37.7 * v
    66.88 < 68.72 - 31.1 * v ∧
    G * (4 * 11.5 ^ 2 / 147 + 72 * v + 2 / 3 * h ^ 2 * (v / 6 + δ ^ 2 / 7)) / 48 ≤
      0.243 + 8.9 * v + 3.44 * δ ^ 2 ∧
    G * (4 * 11.5 ^ 2 / 147 + 72 * v + 2 / 3 * h ^ 2 * v) / 36.87 ≤
      0.317 + 37.7 * v ∧
    11.68 < d + 38 / 13 * ε - 3.44 * δ ^ 2 ∧
    0 < D ∧
    D ≤ 18 - (20.1 * m - 0.757) - (0.317 + 37.7 * v) - 1.71 ∧
    d + 38 / 13 * ε - 3.44 * δ ^ 2 ≤
      18 - (2.39 - 38 / 13 * ε) - (0.243 + 8.9 * v + 3.44 * δ ^ 2) - 4 * v ∧
    80.5 < 147.94 - 50.4 - 69 * m ∧
    36.87 < 68.72 - 31.1 * v - 30 ∧
    48 < 68.72 - 31.1 * v - 18.8 := by
  intro G h d D
  have hd₂ : δ ^ 2 < 0.587 ^ 2 := by
    obtain ⟨hl, hu⟩ := abs_lt.mp hd
    linarith only [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hu)]
  have h₇ : 80.5 < 147.94 - 50.4 - 70 * m := by linarith only [hm']
  dsimp only [G, h, d, D]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hv']
  · linarith only [hv, sq_nonneg δ]
  · rw [div_le_iff₀ (by norm_num)]
    linarith only [hv]
  · linarith only [hd₂, (abs_lt.mp he).1, hv']
  · linarith only [hm', hv']
  · linarith only
  · linarith only
  · exact h₇.trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_right (by norm_num) hm) _)
  · linarith only [hv']
  · linarith only [hv']

end HarmonicMap
