module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The squared cross term in the Gram matrix of (XO)

III.4D.2, `main.tex` lines 14950–14975. The difference between the
endpoint value of lρ³ and its value at l has nonnegative coefficients
in the displacement 0.10 − l.
-/

public section

namespace HarmonicMap

/-- The squared off-diagonal entry is bounded uniformly in the weak singular value. -/
theorem self_xo_gram_cross {l t A B : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : A ^ 2 = l * (1 - 1.63 * l))
    (hb : B ^ 2 = 0.369 ^ 2 * (1 - 1.63 * l) ^ 2 * t) :
    let d := (1 - t) / (1 - 0.30 * t)
    let c := A * B / 2.2 + B * A / 2.6 + (0.20 * A) * (0.102 * B) / 0.30
    7.94 * (14.8 * d) * c ^ 2 ≤ 0.773 * t * d := by
  intro d c
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr ht') (by linarith only [ht'])
  have hr : 0 ≤ 1 - 1.63 * l := by linarith only [hl']
  have hm : l * (1 - 1.63 * l) ^ 3 ≤ 0.10 * 0.837 ^ 3 := by
    have hu := sub_nonneg.mpr hl'
    linarith only [hu, sq_nonneg (0.10 - l), pow_nonneg hu 3, pow_nonneg hu 4]
  let q : ℝ := 1 / 2.2 + 1 / 2.6 + 0.20 * 0.102 / 0.30
  have hc : c = A * B * q := by unfold c q; ring
  have hq : 7.94 * 14.8 * 0.369 ^ 2 * q ^ 2 ≤ 13.17 := by unfold q; norm_num
  calc
    _ = (7.94 * 14.8 * 0.369 ^ 2 * q ^ 2) * (l * (1 - 1.63 * l) ^ 3) * t * d := by
      rw [hc, mul_pow (A * B), mul_pow A B, ha, hb]
      ring
    _ ≤ 13.17 * (0.10 * 0.837 ^ 3) * t * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul hq hm (mul_nonneg hl (pow_nonneg hr 3)) (by norm_num)) ht) hd
    _ ≤ 0.773 * t * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) ht) hd

end HarmonicMap
