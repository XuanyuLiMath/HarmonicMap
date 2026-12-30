module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Final scalar calculation for (G19)

III.1.27, `main.tex` lines 10360–10408. Complete the square in the
displacement from .33. For quadratic mass above .029, the unused
spread factor pays the excess in the product of the two masses.
-/

public section

namespace HarmonicMap

private theorem g_nineteen_square {v B Q : ℝ} (hv : 0 ≤ v)
    (hB : 0 ≤ B) (hQ : 0 ≤ Q) (x : ℝ) :
    (0.80 * Q + 0.0949 * v - 5.913 * B) * x ≤
      0.375 * x ^ 2 + 0.427 * Q ^ 2 + 0.102 * v * Q + 0.0061 * v ^ 2 +
        23.32 * B ^ 2 - 6.30 * B * Q := by
  linarith only [sq_nonneg (0.75 * x - (0.80 * Q + 0.0949 * v - 5.913 * B)),
    sq_nonneg Q, sq_nonneg v, sq_nonneg B, mul_nonneg hv hQ, mul_nonneg hB hQ, mul_nonneg hB hv]

private theorem g_nineteen_cross {v B Q : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.059)
    (hB : 0 ≤ B) (hB' : B ≤ 0.010) (hQ : 0 ≤ Q) (hQ' : Q ≤ 0.044 - 0.29 * v) :
    let b := Real.sqrt (v / 0.059)
    21.77 * B * Q ≤ 0.638 * B + 0.27 * (1 - b) * Q := by
  intro b
  have hb : 0 ≤ 1 - b :=
    sub_nonneg.mpr (Real.sqrt_le_one.mpr (div_le_one_of_le₀ hv' (by norm_num)))
  rcases le_total Q 0.029 with h | h
  · linarith only [mul_le_mul_of_nonneg_left h hB, hB, mul_nonneg hb hQ]
  have hb₂ : b ^ 2 * 0.059 = v := by
    unfold b
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by norm_num)]
  have hq : Q - 0.029 ≤ 0.030 * (1 - b) := by
    linarith only [hQ', hv, hb₂, sq_nonneg (1 - b)]
  linarith only [mul_le_mul_of_nonneg_left hq hB, mul_le_mul_of_nonneg_right hB' hb,
    mul_le_mul_of_nonneg_left h hb, hB, hb]

/-- The scalar form of (G19), retaining the full zonal coefficient on P. -/
theorem self_g_nineteen_scalar {z v ℓ B Q P W : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 0.059) (hl : 0 ≤ ℓ)
    (hB : 0 ≤ B) (hB' : B ≤ 0.010) (hQ : 0 ≤ Q) (hQ' : Q ≤ 0.044 - 0.29 * v)
    (hP : P ≤ Q) :
    let x := z - 0.33
    let b := Real.sqrt (v / 0.059)
    (0.5664 - 0.09490 * z + 0.40 * (0.1482 - 2.51 * v) + 0.18 * v) * v +
      (0.0772 - 0.13632 / 3 - 0.12 * v) * ℓ +
      (7.088 + 5.913 * x - 28.07 * Q + 27.39 * B) * B +
      (0.5219 + 2.17 * ℓ + 0.27 * (1 - b) - 0.80 * x) * Q +
      0.3255 * (Q - P) + 0.80 * W < 0.03394 - 0.375 * x ^ 2 →
    0.545 * v + 0.024 * ℓ + 6.45 * B + (0.50 + 2.17 * ℓ) * P +
      0.80 * (Q - P + W) < 0.03394 := by
  intro x b h
  have hcross : 21.77 * B * Q ≤ 0.638 * B + 0.27 * (1 - b) * Q :=
    g_nineteen_cross hv hv' hB hB' hQ hQ'
  have hq : 0.427 * Q + 0.102 * v ≤ 0.019 := by linarith only [hQ', hv]
  rw [show z = x + 0.33 by unfold x; ring] at h
  linarith only [h, g_nineteen_square hv hB hQ x, hcross, sq_nonneg B,
    hv, hl, hQ, hP, mul_le_mul_of_nonneg_right hv' hv, mul_le_mul_of_nonneg_right hv' hl,
    mul_le_mul_of_nonneg_right hq hQ, mul_le_mul_of_nonneg_left hP hl]

end HarmonicMap
