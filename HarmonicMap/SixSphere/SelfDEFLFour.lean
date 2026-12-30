module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The seventh-column estimate (FL4)

III.3A.1, `main.tex` lines 11890–11920. Eliminate the normalized quadratic
mass and use (G16) for the remaining displacement. Multiplication by the
first harmonic mass restores the units of the seventh-column test.
-/

public section

namespace HarmonicMap

/-- The coefficient from (W7), with the trial constants of III.2A.3. -/
theorem self_de_c_g :
    let δJ : ℝ := 9 / 4
    let Λ := 5 - δJ * 0.68 / (1 + 0.10 / 4)
    Λ ^ 2 / (1.1 * δJ) < 4.971 := by
  norm_num

/-- (FL4) with the mean and quadratic masses divided by the first mass. -/
theorem self_de_fl_four {s z w v ℓ b q c : ℝ} (hs : 0 < s) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hv : 0 ≤ v) (hv' : v < 0.059) (hl : 0 ≤ ℓ) (hb : 0 ≤ b)
    (hc : c ≤ 4.971) (hn : s * w = 1 - s)
    (hd : w + 0.29 * v + 0.060 * ℓ ≤ 0.044)
    (hw' : w ≤ z / 18 + 5 * q / 9 + 4 * b / 3)
    (h : z ≤ 0.3393 + 0.8873 * v - 0.3838 * ℓ - 9.386 * b - 1.55 * q) :
    let l := s * ℓ
    c * (1 / 7 + s * z / 2 + 5 * l / 7) + 12.5 * (1 - s) + (5 / 7 + 1.25) * l <
      1.953 + 4.22 * l - 16.5 * (s * b) := by
  intro l
  have h₁ : 0.845 * z ≤ 0.3393 + 0.8873 * v - 0.3838 * ℓ - 5.666 * b - 2.79 * w := by
    linarith only [h, hw']
  have h₂ : 2.4855 * z + 11.27 * w ≤ 1.134 + 1.73 * v - 1.31 * ℓ - 16.5 * b := by
    linarith only [h₁, hd, hv, hl, hb]
  have h₃ : 2.4855 * z + 11.27 * w < 1.237 - 1.31 * ℓ - 16.5 * b := by
    linarith only [h₂, hv']
  have hl' : 0 ≤ l := mul_nonneg hs.le hl
  have hp : 0 ≤ 1 / 7 + s * z / 2 + 5 * l / 7 := by
    linarith only [mul_nonneg hs.le hz, hl']
  have h₄ := mul_lt_mul_of_pos_left h₃ hs
  have h₅ := mul_le_mul_of_nonneg_right hc hp
  unfold l at h₅ hl' ⊢
  linarith only [h₄, h₅, hl', hn, mul_nonneg hs.le hw]

end HarmonicMap
