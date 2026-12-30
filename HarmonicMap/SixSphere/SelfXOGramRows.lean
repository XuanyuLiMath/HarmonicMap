module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal entries of the Gram matrix in (XO)

III.4D.2, `main.tex` lines 14963–14975. As l decreases from 0.10,
the loss in A² dominates the possible increase in B² in both rows.
The two linear estimates make this comparison without differentiation.
-/

public section

namespace HarmonicMap

/-- Bound both weighted row norms by the coefficients used in the Gram determinant. -/
theorem self_xo_gram_rows {l t A B : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (ha : A ^ 2 = l * (1 - 1.63 * l))
    (hb : B ^ 2 = 0.369 ^ 2 * (1 - 1.63 * l) ^ 2 * t) :
    let d := (1 - t) / (1 - 0.30 * t)
    7.94 * (A ^ 2 / 2.2 + B ^ 2 / 2.6 + (0.20 * A) ^ 2 / 0.30) ≤ 0.391 + 0.292 * t ∧
      (14.8 * d) * (B ^ 2 / 2.2 + A ^ 2 / 2.6 + (0.102 * B) ^ 2 / 0.30) ≤
        (0.477 + 0.691 * t) * d := by
  intro d
  have hA : A ^ 2 ≤ 0.0837 - 0.674 * (0.10 - l) := by
    linarith only [ha, sq_nonneg (0.10 - l)]
  have hρ : 0.369 ^ 2 * (1 - 1.63 * l) ^ 2 ≤ 0.0954 + 0.444 * (0.10 - l) := by
    linarith only [hl', mul_nonneg hl (sub_nonneg.mpr hl')]
  have hB : B ^ 2 ≤ 0.0954 * t + 0.444 * (0.10 - l) := by
    linarith only [hb, mul_le_mul_of_nonneg_right hρ ht,
      mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr ht')]
  constructor
  · ring_nf
    linarith only [hA, hB, hl', ht]
  · have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr ht') (by linarith only [ht'])
    rw [mul_right_comm 14.8 d]
    refine mul_le_mul_of_nonneg_right ?_ hd
    ring_nf
    linarith only [hA, hB, hl', ht]

end HarmonicMap
