module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The lower expression in (G10)

In `main.tex` III.1.17, lines 8580–8620, the lower expression decreases
with the weighted axis mean. Use the pair bound with constant 0.0455
and coefficient 0.073. After clearing denominators, the cubic and
quartic bounds follow from their endpoint chords.
-/

public section

namespace HarmonicMap

/-- Lower bounds for the two-axis trial, with extra room for small axis sum. -/
theorem self_g_ten_lower {a l : ℝ} (ha : 0.26 ≤ a) (ha' : a ≤ 0.53)
    (hl : 0 ≤ l) (hl' : l ≤ 0.16) (hb : 0.418 ≤ a + l) :
    let b := a + l
    let w := (a ^ 2 + l ^ 2) / b
    let Y := 0.168 * ((2 - b) ^ 2 / 10 + (2 * b * w - b ^ 2) / 14) - 0.0143 +
      0.073 * (0.0455 + 0.31 * l) + 0.06394 - 0.06275 * w - (0.00433 + 0.00408 * w) / b
    0.04710 ≤ Y ∧ (b ≤ 0.515 → 0.04830 ≤ Y) := by
  intro b w Y
  change 0.418 ≤ b at hb
  have hb' : b ≤ 0.69 := by unfold b; linarith only [ha', hl']
  have hb0 : 0 < b := by linarith only [hb]
  have hm : 0 ≤ 0.06275 * b + 0.00408 - 0.024 * b ^ 2 := by
    linarith only [hb, mul_le_mul_of_nonneg_left hb' hb0.le]
  have hbw : b * w = a ^ 2 + l ^ 2 := mul_div_cancel₀ _ hb0.ne'
  rcases le_total b 0.53 with h | h
  · have hw : w ≤ b := by
      apply le_of_mul_le_mul_left _ hb0
      rw [hbw]
      unfold b
      linarith only [mul_nonneg (show 0 ≤ a by linarith only [ha]) hl]
    have hcost := mul_nonneg hm (sub_nonneg.mpr hw)
    have hp := mul_nonneg hb0.le hl
    have hlo := sub_nonneg.mpr hb
    constructor
    · have hhi := sub_nonneg.mpr h
      have hc := mul_nonneg hlo hhi
      unfold Y
      rw [le_sub_comm, div_le_iff₀ hb0]
      linarith only [hcost, hp, hlo, hhi, hc, mul_nonneg hc hhi]
    · intro h'
      have hhi := sub_nonneg.mpr h'
      have hc := mul_nonneg hlo hhi
      unfold Y
      rw [le_sub_comm, div_le_iff₀ hb0]
      linarith only [hcost, hp, hlo, hhi, hc, mul_nonneg hc hhi]
  · refine ⟨?_, fun h' => False.elim (by linarith only [h, h'])⟩
    have hw : b * w ≤ b ^ 2 - 1.06 * b + 0.5618 := by
      rw [hbw]
      unfold b
      linarith only [mul_nonneg (sub_nonneg.mpr ha')
        (show 0 ≤ 0.53 - l by linarith only [hl'])]
    have hcost := mul_nonneg hm (sub_nonneg.mpr hw)
    have hp := mul_le_mul_of_nonneg_right
      (show b - 0.53 ≤ l by unfold b; linarith only [ha']) (sq_nonneg b)
    have hlo := sub_nonneg.mpr h
    have hhi := sub_nonneg.mpr hb'
    have hc := mul_nonneg hlo hhi
    unfold Y
    rw [le_sub_comm, div_le_iff₀ hb0]
    apply le_of_mul_le_mul_left _ hb0
    linarith only [hcost, hp, hlo, hhi, hc, mul_nonneg hc hlo, sq_nonneg ((b - 0.53) * (0.69 - b))]

end HarmonicMap
