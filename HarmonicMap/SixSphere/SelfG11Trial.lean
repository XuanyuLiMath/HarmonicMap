module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The normalized centered trial for (G11)

III.1.17, `main.tex` lines 8615–8623. The sixth-axis bound controls
the largest negative deviation from the mean of the first six axes.
The variance lower bound controls both the multiplier and its product
with the variance.
-/

open scoped Real

public section

namespace HarmonicMap

/-- Bounds on the multiplier, the two signed sums and the gain in (J4). -/
theorem self_g_eleven_trial {v L r : ℝ} (hv : 0.088 ≤ v) (hL : 0 ≤ L)
    (hL' : L ^ 2 ≤ 10.5 * v) (hr : 0 ≤ r) (hr' : r ≤ 7 / 6 - 0.53) :
    let τ := 0.019 / √v
    0 ≤ τ ∧ τ ≤ 0.0641 ∧ τ ^ 2 * v = 0.019 ^ 2 ∧ τ * L ≤ 0.0616 ∧
      τ * r ≤ 0.041 ∧ 0.005636 ≤ τ * v := by
  intro τ
  have hv0 : 0 < v := by linarith only [hv]
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have heq : τ ^ 2 * v = 0.019 ^ 2 := by
    unfold τ
    rw [div_pow, Real.sq_sqrt hv0.le, div_mul_cancel₀ _ hv0.ne']
  have ht : τ ≤ 0.0641 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [heq, mul_le_mul_of_nonneg_left hv (sq_nonneg τ)]
  refine ⟨hτ, ht, heq, ?_, ?_, ?_⟩
  · rw [← sq_le_sq₀ (mul_nonneg hτ hL) (by norm_num), mul_pow]
    linarith only [heq, mul_le_mul_of_nonneg_left hL' (sq_nonneg τ)]
  · exact (mul_le_mul ht hr' hr (by norm_num)).trans (by norm_num)
  · apply le_of_sq_le_sq _ (mul_nonneg hτ hv0.le)
    rw [mul_pow]
    linarith only [hv, congrArg (· * v) heq]

/-- The centered entries on the six larger axes satisfy the signed bounds of (J4). -/
theorem self_g_eleven_entry {X y τ : ℝ} (hx : 0.53 ≤ X) (hx' : X ≤ 1.89)
    (hy : 1.14 ≤ y) (hy' : y ≤ 7 / 6) (ht : 0 ≤ τ) (ht' : τ ≤ 0.0641) :
    -0.026 ≤ -τ * (X - y) / X ∧ -τ * (X - y) / X ≤ 0.10 := by
  have hx0 : 0 < X := by linarith only [hx]
  have hτ := mul_le_mul_of_nonneg_right ht' hx0.le
  rw [le_div_iff₀ hx0, div_le_iff₀ hx0]
  constructor
  · have h : X - y ≤ 0.397 * X := by linarith only [hx', hy]
    linarith only [hx0, hτ, mul_le_mul_of_nonneg_left h ht]
  · have h : y - X ≤ 1.21 * X := by linarith only [hx, hy']
    linarith only [hx0, hτ, mul_le_mul_of_nonneg_left h ht]

end HarmonicMap
