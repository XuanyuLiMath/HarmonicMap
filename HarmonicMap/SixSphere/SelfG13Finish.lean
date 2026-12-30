module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Final payments for the improved stress variation

III.1.21, `main.tex` lines 9263–9423. The separate mean payments
2.82 and 3.28 leave room for the new projection and exterior costs.
-/

public section

namespace HarmonicMap

/-- The mixed terms and the reserve fit within the available coefficients. -/
theorem self_g_thirteen_finish
    {main o ro H m E R q b U qc T A X Y N L : ℝ}
    (hX : X ≤ 1.754) (hH : 0.57375 ≤ H) (hm : 6.58 ≤ m)
    (hr : 0 ≤ ro) (he : 0 ≤ E) (hq : 0 ≤ q) (hu : 0 ≤ U)
    (hR : R = 1 + 6 * E) (ho : o = H - 0.10 - 13 / 44 * 0.44 * (X - 1))
    (hb : 0 ≤ (qc - 0.78) * q - (b + 1.15) * U + T + A)
    (hg : main + o * ro + ((m - (2.82 + 3.497 + 0.201)) * E - 0.0078 * R +
      (qc - (0.119 + 0.17 + 0.286 + 0.201)) * q -
      (b + (0.119 + 0.30 + 0.346 + 0.201 + 0.2008125 * (X - 1))) * U + T + A) + Y + N - L ≤ 0.66) :
    main - 0.0078 + Y + N - L ≤ 0.66 := by
  obtain ⟨ho', he', hq', hu'⟩ :
      0 ≤ o ∧ 2.82 + 3.497 + 0.201 + 6 * 0.0078 ≤ m ∧ (0.119 : ℝ) + 0.17 + 0.286 + 0.201 ≤ 0.78 ∧
      0.119 + 0.30 + 0.346 + 0.201 + 0.2008125 * (X - 1) ≤ 1.15 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hX, hH, hm, ho]
  rw [hR] at hg
  linarith only [hb, hg, mul_nonneg ho' hr, mul_le_mul_of_nonneg_right he' he,
    mul_le_mul_of_nonneg_right hq' hq, mul_le_mul_of_nonneg_right hu' hu]

end HarmonicMap
