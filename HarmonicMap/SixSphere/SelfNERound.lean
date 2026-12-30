module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Signed rounding of the symmetric source

III.7B.3 of `main.tex`, (7B.2). Keep the entire shifted quadratic
for the joint completion in III.7D.3.
-/

public section

namespace HarmonicMap

private theorem ne_round_error (a c : ℝ) {x M : ℝ} (hx : |x| ≤ M)
    (hc : |c - a * Real.sqrt 6| ≤ 0.08 * Real.sqrt 6) :
    (a * x - 0.08 * M) * Real.sqrt 6 ≤ c * x := by
  have h : |(c - a * Real.sqrt 6) * x| ≤ 0.08 * Real.sqrt 6 * M := by
    rw [abs_mul]
    exact mul_le_mul hc hx (abs_nonneg _) (by positivity)
  linarith only [(abs_le.mp h).1]

/-- The rounded scalar charges with the shifted matrix contribution retained. -/
theorem self_ne_round (p X V Y B Z W : ℝ) (hp : 0 ≤ p) (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hy : |Y| ≤ X * V) (hb : |B| ≤ 0.1203 * p * X ^ 2)
    (hz : |Z| ≤ 0.1203 * p * X * V) (hw : |W| ≤ 0.1203 * p * V ^ 2) :
    let s := 0.1203 * p
    let J := 21.64 * (B + s * X ^ 2) - 33.05 * (Z + s * Y) +
      33.05 ^ 2 / (4 * 21.64) * (W + s * V ^ 2)
    (-2.615) * p * X ^ 2 + 3.976 * p * Y - 0.012 * p * X * V - 7.46 * p * V ^ 2 + J ≤
      (9095475973 / 171600000 * B - 648280687 / 8008000 * Z - 3692209 / 42000 * W) /
        Real.sqrt 6 := by
  intro s J
  have hl : 2.449 ≤ Real.sqrt 6 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hu : Real.sqrt 6 ≤ 2.45 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hB := ne_round_error 21.64 (9095475973 / 171600000) hb
    (by apply abs_le.mpr; constructor <;> linarith only [hl, hu])
  have hZ := ne_round_error (-33.05) (-648280687 / 8008000) hz
    (by apply abs_le.mpr; constructor <;> linarith only [hl, hu])
  have hW := ne_round_error (-35.89) (-3692209 / 42000) hw
    (by apply abs_le.mpr; constructor <;> linarith only [hl, hu])
  refine le_trans (b := 21.64 * B - 33.05 * Z - 35.89 * W -
    0.08 * s * (X ^ 2 + X * V + V ^ 2)) ?_ ?_
  · unfold J s
    rw [show (33.05 : ℝ) ^ 2 / (4 * 21.64) = 436921 / 34624 by norm_num]
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp hy).2 hp, (abs_le.mp hw).2,
      mul_nonneg hp (sq_nonneg X), mul_nonneg hp (sq_nonneg V), mul_nonneg hp (mul_nonneg hx hv)]
  · rw [le_div_iff₀ (by positivity)]
    unfold s
    linarith only [hB, hZ, hW]

end HarmonicMap
