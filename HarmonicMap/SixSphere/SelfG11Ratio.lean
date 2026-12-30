module

public import HarmonicMap.SixSphere.SelfStressLarge
import Mathlib.Tactic.Linarith

/-!
# Pair contributions for the centered trial

III.1.17, `main.tex` lines 8625–8631. The first six axes all lie
between .53 and 1.89. For pairs meeting the last axis we use the
mean of the first six, including when the last axis vanishes.
-/

public section

namespace HarmonicMap

/-- The numerical specialization of (RE) for (G11). -/
theorem self_g_eleven_ratio {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (ha : Antitone x)
    (hl : 0 ≤ x (Fin.last 6)) (hl' : x (Fin.last 6) ≤ 0.16)
    (h₆ : 0.53 ≤ x 5) (hX : x 0 ≤ 1.89) :
    let l := x (Fin.last 6)
    6 / 7 * (spread x - (1 - l) ^ 2 / 6) * 0.684 + 0.31 * l ≤ spread x * pairRatio x := by
  intro l
  let y := (7 - l) / 6
  have hr (i j : Fin 6) (hij : i < j) :
      0.684 ≤ 4 * x i.castSucc * x j.castSucc / (x i.castSucc + x j.castSucc) ^ 2 := by
    have hj : j.castSucc ≤ (5 : Fin 7) := Nat.le_of_lt_succ j.isLt
    exact le_trans (by norm_num) (self_stress_ratio_endpoint (by norm_num) (h₆.trans (ha hj))
      (ha (Fin.castSucc_lt_castSucc_iff.mpr hij).le) ((ha (Fin.zero_le _)).trans hX))
  refine le_trans ?_ (self_stress_ratio hs ha hl hr)
  apply add_le_add_right
  change 0.31 * l ≤ (1 - l) ^ 2 / 6 * (4 * y * l / (y + l) ^ 2)
  change 0 ≤ l at hl
  change l ≤ 0.16 at hl'
  have hy : 1.14 ≤ y := by unfold y; linarith only [hl']
  have hp : 0 < y + l := by linarith only [hy, hl]
  have hsum : y + l ≤ 1.30 := by unfold y; linarith only [hl']
  have hsq : 0.84 ^ 2 ≤ (1 - l) ^ 2 := by
    linarith only [hl', sq_nonneg (l - 0.16)]
  have hq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hsum 2) hl
  rw [← mul_div_assoc, le_div_iff₀ (pow_pos hp 2)]
  have hyl := mul_le_mul_of_nonneg_right hy hl
  linarith only [mul_le_mul_of_nonneg_right hsq (mul_nonneg (show 0 ≤ y by
    linarith only [hy]) hl), hq, hyl, hl]

end HarmonicMap
