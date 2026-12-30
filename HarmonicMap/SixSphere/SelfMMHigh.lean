module

public import HarmonicMap.SixSphere.SelfMMChord
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolation for the last symmetric potential

III.7C.4 of `main.tex`. The denominator is
fixed while the numerator varies quadratically with b.
-/

public section

namespace HarmonicMap

private theorem mm_square {b D : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hd : 0 < D) :
    (29.795 + 14.2 * b) ^ 2 / (4 * D) ≤
      (1 - b) * (29.795 ^ 2 / (4 * D)) + b * ((29.795 + 14.2) ^ 2 / (4 * D)) := by
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by linarith only [hd])
  linarith only [mul_nonneg hb (sub_nonneg.mpr hb')]

/-- The endpoint estimates imply the same affine bound for the third term of (FI6). -/
theorem self_mm_high {g b ν x z : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hν : 0 ≤ ν) (hx : 0 ≤ x) (hz : 0 ≤ z) (hn : 1.5 * x ≤ ν)
    (hl : 32.4 ≤ 32.4 + 2337 * ν - 972 * x + 1258 * z)
    (hu : 32.4 + 2337 * ν - 972 * x + 1258 * z ≤ 55.5)
    (he : 0 ≤ 1.68 + 0.48 * g - 355 * x - 117 * z) :
    let J := 10.81 - 1032 * ν - 1007 * x - 782 * z
    let K := 1.05 - 702 * ν - 778 * x - 481 * z - 0.48 * g
    let D := 32.4 + 2337 * ν - 972 * x + 1258 * z
    (1 - b) * J + b * K ≤
      17.67 - 1320 * ν - 886 * x - 936 * z - (29.795 + 14.2 * b) ^ 2 / (4 * D) := by
  intro J K D
  have hd : 0 < D := by unfold D; linarith only [hl]
  have hk : K ≤ 2.73 - 692 * ν - 1148 * x - 598 * z := by
    unfold K
    linarith only [he, hn]
  obtain ⟨h₁, h₂⟩ := self_mm_chord hν hx hz hl hu
  have h₃ := mm_square hb hb' hd
  unfold J D at *
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb'),
    mul_le_mul_of_nonneg_left (hk.trans h₂) hb, h₃]

end HarmonicMap
