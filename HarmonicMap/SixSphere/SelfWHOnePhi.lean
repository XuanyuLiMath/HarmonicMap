module

public import HarmonicMap.Defs.SelfWHLower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Uniform and localized gains from the lower potential

III.4F.1 of `main.tex`. In (WH4), clear the pole at zero and expand on each interval
in powers of the distances from the endpoints.
-/

public section

namespace HarmonicMap

private theorem wh_one_phi_clear {s : ℝ} (hs : 0 < s) :
    (selfWHOnePhi s - 28.65) * s =
      5.257 - 25.893 * s + 38.84 * s ^ 2 - 13.915 * s ^ 3 - 4.15 * s ^ 4 + 0.139 * s ^ 5 := by
  unfold selfWHOnePhi
  field_simp
  ring

private theorem wh_one_phi_row0 {s : ℝ} (hs : 0 < s) (hr : s ≤ 0.25) :
    3.9 ≤ selfWHOnePhi s - 28.65 := by
  have hv := sub_nonneg.mpr hr
  apply le_of_mul_le_mul_right _ hs
  rw [wh_one_phi_clear hs]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < (0.25 - 0 : ℝ) ^ 5 by norm_num)
  calc
    0 ≤ 5.257 * (0.25 - s) ^ 5 +
        18.83675 * s * (0.25 - s) ^ 4 +
        25.2045 * s ^ 2 * (0.25 - s) ^ 3 +
        14.945578125 * s ^ 3 * (0.25 - s) ^ 2 +
        3.3234453125 * s ^ 4 * (0.25 - s) +
        0.0027529296875 * s ^ 5 := by positivity
    _ = _ := by ring

private theorem wh_one_phi_row1 {s : ℝ} (hs : 0 < s) (hr : s ≤ 0.2) :
    7.5 ≤ selfWHOnePhi s - 28.65 := by
  have hv := sub_nonneg.mpr hr
  apply le_of_mul_le_mul_right _ hs
  rw [wh_one_phi_clear hs]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < (0.2 - 0 : ℝ) ^ 5 by norm_num)
  calc
    0 ≤ 5.257 * (0.2 - s) ^ 5 +
        19.6064 * s * (0.2 - s) ^ 4 +
        27.4092 * s ^ 2 * (0.2 - s) ^ 3 +
        17.04788 * s ^ 3 * (0.2 - s) ^ 2 +
        4.00212 * s ^ 4 * (0.2 - s) +
        0.01408448 * s ^ 5 := by positivity
    _ = _ := by ring

private theorem wh_one_phi_row2 {s : ℝ} (hs : 0 < s) (hr : s ≤ 0.15) :
    14.6 ≤ selfWHOnePhi s - 28.65 := by
  have hv := sub_nonneg.mpr hr
  apply le_of_mul_le_mul_right _ hs
  rw [wh_one_phi_clear hs]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < (0.15 - 0 : ℝ) ^ 5 by norm_num)
  calc
    0 ≤ 5.257 * (0.15 - s) ^ 5 +
        20.21105 * s * (0.15 - s) ^ 4 +
        29.1481 * s ^ 2 * (0.15 - s) ^ 3 +
        18.701036875 * s ^ 3 * (0.15 - s) ^ 2 +
        4.5148728125 * s ^ 4 * (0.15 - s) +
        0.0078964928125 * s ^ 5 := by positivity
    _ = _ := by ring

private theorem wh_one_phi_row3 {s : ℝ} (hs : 0 < s) (hr : s ≤ 0.1) :
    30 ≤ selfWHOnePhi s - 28.65 := by
  have hv := sub_nonneg.mpr hr
  apply le_of_mul_le_mul_right _ hs
  rw [wh_one_phi_clear hs]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < (0.1 - 0 : ℝ) ^ 5 by norm_num)
  calc
    0 ≤ 5.257 * (0.1 - s) ^ 5 +
        20.6957 * s * (0.1 - s) ^ 4 +
        30.6012 * s ^ 2 * (0.1 - s) ^ 3 +
        20.185485 * s ^ 3 * (0.1 - s) ^ 2 +
        5.064755 * s ^ 4 * (0.1 - s) +
        0.04177139 * s ^ 5 := by positivity
    _ = _ := by ring

private theorem wh_one_phi_row4 {s : ℝ} (hs : 0 < s) (hr : s ≤ 0.35) :
    2 / s - 5 ≤ selfWHOnePhi s - 28.65 := by
  have hv := sub_nonneg.mpr hr
  apply le_of_mul_le_mul_right _ hs
  rw [wh_one_phi_clear hs]
  rw [sub_mul, div_mul_cancel₀ _ hs.ne']
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < (0.35 - 0 : ℝ) ^ 5 by norm_num)
  calc
    0 ≤ 3.257 * (0.35 - s) ^ 5 +
        8.97245 * s * (0.35 - s) ^ 4 +
        8.0777 * s ^ 2 * (0.35 - s) ^ 3 +
        2.371794375 * s ^ 3 * (0.35 - s) ^ 2 +
        0.0530128125 * s ^ 4 * (0.35 - s) +
        0.0441984915625 * s ^ 5 := by positivity
    _ = _ := by ring

private theorem wh_one_phi_row5 {s : ℝ} (hs : 0 < s) (hl : 0.35 ≤ s) (hr : s ≤ 0.4) :
    2 / s - 5 ≤ selfWHOnePhi s - 28.65 := by
  have hu := sub_nonneg.mpr hl
  have hv := sub_nonneg.mpr hr
  apply le_of_mul_le_mul_right _ hs
  rw [wh_one_phi_clear hs]
  rw [sub_mul, div_mul_cancel₀ _ hs.ne']
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < (0.4 - 0.35 : ℝ) ^ 5 by norm_num)
  calc
    0 ≤ 0.0441984915625 * (0.4 - s) ^ 5 +
        0.24498955 * (s - 0.35) * (0.4 - s) ^ 4 +
        0.591069775 * (s - 0.35) ^ 2 * (0.4 - s) ^ 3 +
        0.7428126 * (s - 0.35) ^ 3 * (0.4 - s) ^ 2 +
        0.4713572 * (s - 0.35) ^ 4 * (0.4 - s) +
        0.11882336 * (s - 0.35) ^ 5 := by positivity
    _ = _ := by ring

private theorem wh_one_phi_row6 {s : ℝ} (hs : 0 < s) (hl : 0.4 ≤ s) (hr : s ≤ 0.5) :
    0 ≤ selfWHOnePhi s - 28.65 := by
  have hu := sub_nonneg.mpr hl
  have hv := sub_nonneg.mpr hr
  apply le_of_mul_le_mul_right _ hs
  rw [wh_one_phi_clear hs]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < (0.5 - 0.4 : ℝ) ^ 5 by norm_num)
  calc
    0 ≤ 0.11882336 * (0.5 - s) ^ 5 +
        0.339636 * (s - 0.4) * (0.5 - s) ^ 4 +
        0.35278 * (s - 0.4) ^ 2 * (0.5 - s) ^ 3 +
        0.188425 * (s - 0.4) ^ 3 * (0.5 - s) ^ 2 +
        0.08255 * (s - 0.4) ^ 4 * (0.5 - s) +
        0.02609375 * (s - 0.4) ^ 5 := by positivity
    _ = _ := by ring

private theorem wh_one_phi_row7 {s : ℝ} (hs : 0 < s) (hl : 0.5 ≤ s) (hr : s ≤ 1) :
    0 ≤ selfWHOnePhi s - 28.65 := by
  have hu := sub_nonneg.mpr hl
  have hv := sub_nonneg.mpr hr
  apply le_of_mul_le_mul_right _ hs
  rw [wh_one_phi_clear hs]
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < (1 - 0.5 : ℝ) ^ 5 by norm_num)
  calc
    0 ≤ 0.02609375 * (1 - s) ^ 5 +
        0.3700625 * (s - 0.5) * (1 - s) ^ 4 +
        4.198375 * (s - 0.5) ^ 2 * (1 - s) ^ 3 +
        7.90225 * (s - 0.5) ^ 3 * (1 - s) ^ 2 +
        4.3215 * (s - 0.5) ^ 4 * (1 - s) +
        0.278 * (s - 0.5) ^ 5 := by positivity
    _ = _ := by ring

/-- The gain in the even antipodal sector of (WH4), including the four cap bounds. -/
theorem self_wh_one_phi {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) :
    let δ := selfWHOnePhi s - 28.65
    max 0 (2 / s - 5) ≤ δ ∧
    (s ≤ 0.25 → 3.9 ≤ δ) ∧ (s ≤ 0.2 → 7.5 ≤ δ) ∧
    (s ≤ 0.15 → 14.6 ≤ δ) ∧ (s ≤ 0.1 → 30 ≤ δ) := by
  intro δ
  refine ⟨?_, wh_one_phi_row0 hs, wh_one_phi_row1 hs, wh_one_phi_row2 hs, wh_one_phi_row3 hs⟩
  rcases le_total s 0.4 with hl | hl
  · have h : 2 / s - 5 ≤ δ := by
      rcases le_total s 0.35 with ht | ht
      · exact wh_one_phi_row4 hs ht
      exact wh_one_phi_row5 hs ht hl
    exact max_le ((sub_nonneg.mpr ((le_div_iff₀ hs).mpr (by linarith))).trans h) h
  have h : 0 ≤ δ := by
    rcases le_total s 0.5 with ht | ht
    · exact wh_one_phi_row6 hs hl ht
    exact wh_one_phi_row7 hs ht hu
  exact max_le h ((sub_nonpos.mpr ((div_le_iff₀ hs).mpr (by linarith))).trans h)

end HarmonicMap
