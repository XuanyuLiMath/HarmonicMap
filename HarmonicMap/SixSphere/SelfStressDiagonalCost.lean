module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar costs for the full stress variation

III.1.16, `main.tex` lines 8235–8261. Keep the factor 1 - s
until combining the linear and quadratic costs. Only then use the
upper bound from the even-degree identity.
-/

public section

namespace HarmonicMap

/-- The first two columns of the diagonal costs and the linear loss.
The final column is estimated separately by the axis products. -/
theorem self_stress_diagonal_cost {s t d q e T X β τ l M Zt Zd Zc Zm Zq Ze : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (he : 0 ≤ e) (hT : 0 ≤ T) (hT' : T ≤ M) (hX : l ≤ X)
    (hr : 1 - s ≤ t * (1 / 18 + 5 * q / 9 + 4 * e / 3))
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ l = 0.16 ∧ M = 0.0076 ∧ Zt = 2.669 ∧ Zd = 0.01157 ∧
         Zc = 0.00358 ∧ Zm = 1.803 ∧ Zq = 0.080 ∧ Ze = 0.153) ∨
        (β = 0.48 ∧ τ = 0.0475 ∧ l = 0.307 ∧ M = 0.0037 ∧ Zt = 3.014 ∧ Zd = 0.0328 ∧
         Zc = 0.0053 ∧ Zm = 2.04 ∧ Zq = 0.077 ∧ Ze = 0.164)) :
    let H : ℝ := 49 / 9
    β * (6 * τ * (1 - X) * (1 - s) +
      (5.5 + 5 * (1 - s) + H * (1 / 7 + t / 2)
        + 2 * t * (7 * q + 4 * (1 + 6 * e) / 9 - 32 * q / 9)) * T
      + (5 + 5 * H - 2) * s / 7 * (7 * τ ^ 2 * d)) ≤
      s * (Zt * T + Zd * d) + t * (Zc + Zm * T + Zq * q + Ze * e) := by
  intro H
  have hxl := mul_le_mul_of_nonneg_right hX (sub_nonneg.mpr hs')
  have hrt := mul_le_mul_of_nonneg_right hr hT
  have hqT := mul_le_mul_of_nonneg_left hT' (mul_nonneg ht hq)
  have heT := mul_le_mul_of_nonneg_left hT' (mul_nonneg ht he)
  unfold H
  rcases hrow with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  all_goals
    linarith only [hxl, hr, hrt, hqT, heT, ht, mul_nonneg hs hd, mul_nonneg hs hT,
      mul_nonneg ht hT, mul_nonneg ht hq, mul_nonneg ht he]

end HarmonicMap
