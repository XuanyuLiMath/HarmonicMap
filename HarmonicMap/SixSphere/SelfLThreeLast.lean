module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The last-axis trial in (L3)

III.1.15, `main.tex` lines 8085–8103. Clearing the positive denominators
gives cubics on the three intervals. Each is bounded below by its chord
using the product of the distances to the endpoints.
-/

public section

namespace HarmonicMap

/-- The single-entry adjustment and the additional mean contribution
retained on the last interval. -/
theorem self_l_three_last {l : ℝ} (hl : 0.20 ≤ l) (hl' : l ≤ 0.72) :
    let p := min 0.14 (0.05 / l)
    let f := (1 - l) * (1.14 + 0.176 / (1 + l))
    let Y := l * p * (f - (1.731 + 1.156 * l) * p)
    let B := 0.230 * (l * p) - 1.13 * (l * p ^ 2)
    (l ≤ 5 / 14 → 0.020 ≤ Y) ∧
      (5 / 14 ≤ l → l ≤ 0.60 → 0.0148 ≤ Y) ∧
      (0.60 ≤ l → 0.0084 ≤ Y ∧ 0.0067 ≤ B) := by
  intro p f Y B
  have hpos : 0 < l := by linarith only [hl]
  have hp (h : 5 / 14 ≤ l) : p = 0.05 / l :=
    min_eq_right ((div_le_iff₀ hpos).mpr (by linarith only [h]))
  have hc : l * (0.05 / l) = 0.05 := mul_div_cancel₀ _ hpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    have hp' : p = 0.14 := min_eq_left ((le_div_iff₀ hpos).mpr (by linarith only [hu]))
    have h := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
    unfold Y f
    rw [hp']
    field_simp
    linarith only [hl, hu, h, mul_nonneg hpos.le h]
  · intro ha hb
    have h := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
    unfold Y f
    rw [hp ha, hc]
    field_simp
    linarith only [ha, hb, h, mul_nonneg hpos.le h]
  · intro ha
    have hp' := hp (by linarith only [ha])
    constructor
    · have h := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hl')
      unfold Y f
      rw [hp', hc]
      field_simp
      linarith only [ha, hl', h, mul_nonneg hpos.le h]
    · unfold B
      rw [hp', hc, sq, ← mul_assoc l, hc]
      field_simp
      linarith only [ha]

end HarmonicMap
