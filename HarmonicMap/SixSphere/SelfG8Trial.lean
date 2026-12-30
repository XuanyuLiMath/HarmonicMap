module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The normalized centered trial for (G8)

III.1.15, `main.tex` lines 8120–8125. The choice of the multiplier fixes
its squared product with the variance. The two Cauchy bounds then give
uniform bounds on the weighted sums in (J4).
-/

open scoped Real

public section

namespace HarmonicMap

/-- Bounds for the centered multiplier and the two sums over signed entries. -/
theorem self_g_eight_trial {v L r : ℝ} (hv : 1 / 12 ≤ v) (hL : 0 ≤ L)
    (hL' : L ^ 2 ≤ 10.5 * v) (hr : 0 ≤ r) (hr' : r ^ 2 ≤ 35 * v / 6) :
    let τ := 0.0174 / √v
    0 ≤ τ ∧ τ ≤ 0.0603 ∧ τ ^ 2 * v = 0.0174 ^ 2 ∧ τ * L ≤ 0.0564 ∧
      τ * r ≤ 0.0421 ∧ 0.0174 / √12 ≤ τ * v := by
  intro τ
  have hv0 : 0 < v := by linarith only [hv]
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have heq : τ ^ 2 * v = 0.0174 ^ 2 := by
    unfold τ
    rw [div_pow, Real.sq_sqrt hv0.le, div_mul_cancel₀ _ hv0.ne']
  refine ⟨hτ, ?_, heq, ?_, ?_, ?_⟩
  · apply le_of_sq_le_sq _ (by norm_num)
    linarith only [heq, mul_le_mul_of_nonneg_left hv (sq_nonneg τ)]
  · rw [← sq_le_sq₀ (mul_nonneg hτ hL) (by norm_num), mul_pow]
    linarith only [heq, mul_le_mul_of_nonneg_left hL' (sq_nonneg τ)]
  · rw [← sq_le_sq₀ (mul_nonneg hτ hr) (by norm_num), mul_pow]
    linarith only [heq, mul_le_mul_of_nonneg_left hr' (sq_nonneg τ)]
  · apply le_of_sq_le_sq _ (mul_nonneg hτ hv0.le)
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12), mul_pow]
    linarith only [hv, congrArg (· * v) heq]

/-- The first six entries lie in the signed interval used in (J4). -/
theorem self_g_eight_entry {X y τ : ℝ} (hx : 0.45 ≤ X) (hx' : X ≤ 1.89)
    (hy : 6.8 / 6 ≤ y) (hy' : y ≤ 7 / 6) (ht : 0 ≤ τ) (ht' : τ ≤ 0.0603) :
    -0.026 ≤ -τ * (X - y) / X ∧ -τ * (X - y) / X ≤ 0.10 := by
  have hx0 : 0 < X := by linarith only [hx]
  have hτ := mul_le_mul_of_nonneg_right ht' hx0.le
  rw [le_div_iff₀ hx0, div_le_iff₀ hx0]
  constructor
  · have h : X - y ≤ 0.41 * X := by linarith only [hx', hy]
    linarith only [hx0, hτ, mul_le_mul_of_nonneg_left h ht]
  · have h : y - X ≤ 1.60 * X := by linarith only [hx, hy']
    linarith only [hx0, hτ, mul_le_mul_of_nonneg_left h ht]

end HarmonicMap
