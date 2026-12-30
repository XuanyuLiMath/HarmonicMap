module

public import HarmonicMap.SixSphere.SelfOCThreeB
public import HarmonicMap.SixSphere.SelfOCThreeV
public import HarmonicMap.SixSphere.SelfOCThreePrice
public import HarmonicMap.SixSphere.SelfOCThreeUnit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allocating the two columns in the odd pair

III.5E.1 of `main.tex`. The coefficient of the derivative is handled
separately, so the weight of the trace occurs only in the first
column.
-/

public section

namespace HarmonicMap

/-- Scale the unit derivative estimate by the angular coefficient of the derivative. -/
theorem self_oc_three_column (p : ℕ) (hp : p ≤ 3) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (d : ℝ) : selfOCThreeBlock p r 0 0 d ≤ d ^ 2 * 0.885 := by
  have he : selfOCThreeBlock p r 0 0 d = d ^ 2 * selfOCThreeBlock p r 0 0 1 := by
    unfold selfOCThreeBlock
    dsimp only
    split_ifs <;> ring
  rw [he]
  exact mul_le_mul_of_nonneg_left (self_oc_three_unit p hp hr hr') (sq_nonneg _)

/-- The two angular bounds and the derivative columns together have squared bound four. -/
theorem self_oc_three_scalar {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hy : 0 < selfOCY r) :
    let s := r ^ 2
    let x := 1 - s
    let L := 5.35 + 2.2 * x / s
    let C := 20 * selfOCThreeCapB r / s
    let D := 280 * selfOCThreeCapV r / s
    let A := (C / 20 + D / 280) / (selfOCY r * L)
    let B := ((13 + 6 * x) ^ 2 * 0.885 / 20 + 16 ^ 2 * 0.885 / 280) / selfOCY r
    0 ≤ C ∧ 0 ≤ D ∧ (∀ p ≤ 3, selfOCThreeB p r ≤ C) ∧
      (∀ p ≤ 3, selfOCThreeV p r ≤ D) ∧ A + 4 * x * s / 0.4 * B ≤ 4 := by
  intro s x L C D A B
  have hs : 0 < s := pow_pos hr 2
  have hx : 0 ≤ x := sub_nonneg.mpr (pow_le_one₀ hr.le hr')
  have hl : 0 < L := by unfold L; positivity
  obtain ⟨hb, hv⟩ := self_oc_three_caps hr.le hr'
  refine ⟨by unfold C; positivity, by unfold D; positivity, ?_, ?_, ?_⟩
  · intro p hp
    apply (le_div_iff₀ hs).mpr
    unfold s
    linarith only [self_oc_three_b p hp hr.le hr']
  · intro p hp
    apply (le_div_iff₀ hs).mpr
    unfold s
    linarith only [self_oc_three_v p hp hr.le hr']
  · have hsl : s * L = 2.2 + 3.15 * s := by
      unfold L x
      field_simp
      ring
    have hs₁ : s * (C / 20 + D / 280) = selfOCThreeCapB r + selfOCThreeCapV r := by
      unfold C D
      field_simp
    have h₁ := self_oc_three_price hr.le hr'
    change _ ≤ (2.2 + 3.15 * s) * (4 * selfOCY r -
      8.85 * s * x * ((19 - 6 * s) ^ 2 / 20 + 0.915)) at h₁
    rw [← hsl, ← hs₁, show 19 - 6 * s = 13 + 6 * x by unfold x; ring] at h₁
    apply le_of_mul_le_mul_left _ (mul_pos hs (mul_pos hy hl))
    unfold A B
    have he : s * (selfOCY r * L) * ((C / 20 + D / 280) / (selfOCY r * L) +
        4 * x * s / 0.4 * (((13 + 6 * x) ^ 2 * 0.885 / 20 + 16 ^ 2 * 0.885 / 280) /
          selfOCY r)) =
        s * (C / 20 + D / 280) + s * L *
          (8.85 * s * x * ((13 + 6 * x) ^ 2 / 20 + 16 ^ 2 / 280)) := by
      field_simp
      ring
    rw [he]
    linarith only [h₁, show 0 ≤ s * L * (s * x) by positivity]

end HarmonicMap
