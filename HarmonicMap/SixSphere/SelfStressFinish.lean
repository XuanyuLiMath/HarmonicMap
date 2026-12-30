module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Final payments for the full stress variation

III.1.16, `main.tex` lines 8353–8369 and 8383–8427. Pay the reserve
from the mean coefficient, and use the remaining positive quadratic
and higher even contributions in the two rows.
-/

public section

namespace HarmonicMap

/-- The mixed terms and the reserve fit within the available coefficients. -/
theorem self_stress_finish
    {main o ro H m E R q b U qc T A X Y N L σ ZE cP vC q₀ u₀ ZQ ZU c' rc qq uu mmin xM : ℝ}
    (hrow : (σ = 2.82 ∧ ZE = 3.484 ∧ cP = 0.161 ∧ vC = 0.152 ∧ q₀ = 0.133 ∧ u₀ = 0.264 ∧
         ZQ = 0.269 ∧ ZU = 0.327 ∧ c' = 0.240975 ∧ rc = 0.0073 ∧ qq = 0.715 ∧
         uu = 1.15 ∧ mmin = 6.58 ∧ xM = 1.89) ∨
        (σ = 2.32 ∧ ZE = 3.872 ∧ cP = 0.303 ∧ vC = 0.062 ∧ q₀ = 0.13 ∧ u₀ = 0.18 ∧
         ZQ = 0.178 ∧ ZU = 0.176 ∧ c' = 0.3024 ∧ rc = 0.009 ∧ qq = 0.68 ∧ uu = 0.95 ∧
         mmin = 6.9 ∧ xM = 1.693))
    (hX : X ≤ xM) (hH : 0.57375 ≤ H) (hm : mmin ≤ m)
    (hr : 0 ≤ ro) (he : 0 ≤ E) (hq : 0 ≤ q) (hu : 0 ≤ U)
    (hR : R = 1 + 6 * E) (ho : o = H - 0.10 - 13 / 44 * 0.44 * (X - 1))
    (hb : 0 ≤ (qc - qq) * q - (b + uu) * U + T + A)
    (hg : main + o * ro + ((m - (σ + ZE + cP)) * E - rc * R +
      (qc - (vC + q₀ + ZQ + cP)) * q -
      (b + (vC + u₀ + ZU + cP + c' * (X - 1))) * U + T + A) + Y + N - L ≤ 0.66) :
    main - rc + Y + N - L ≤ 0.66 := by
  obtain ⟨ho', he', hq', hu'⟩ :
      0 ≤ o ∧ σ + ZE + cP + 6 * rc ≤ m ∧ vC + q₀ + ZQ + cP ≤ qq ∧
      vC + u₀ + ZU + cP + c' * (X - 1) ≤ uu := by
    rcases hrow with
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals
      refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hX, hH, hm, ho]
  rw [hR] at hg
  linarith only [hb, hg, mul_nonneg ho' hr, mul_le_mul_of_nonneg_right he' he,
    mul_le_mul_of_nonneg_right hq' hq, mul_le_mul_of_nonneg_right hu' hu]

end HarmonicMap
