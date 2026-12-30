module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Scalar bounds for the trace-free cubic residual

III.3D.1, `main.tex` lines 12946–12966, (FI3). Bound the quotient
in J before estimating the residual coefficient. After clearing its
positive denominator the endpoint comparisons use the nonnegative
products of the endpoint distances with a + A − 1.8.
-/

public section

namespace HarmonicMap

/-- Bounds for the constant, linear and quadratic coefficients of the residual. -/
theorem self_fi_residual_rates {v A : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.059)
    (ha : 1.0625 ≤ A) (ha' : A ≤ 1.081) :
    let m₀ := 0.38 - 99 / 128 * 12.9 * v
    let m₂ : ℝ := 4.5 - 99 / 128 * (38 / 13)
    let J := (12 + m₂) * A - m₀ / (2 * A)
    |m₀| ≤ 0.38 ∧ 14.9 < J ∧ J < 15.51 ∧
      ∀ a : ℝ, 0.75 ≤ a → a ≤ 1.325 → |m₂ / (a + A) + 2.660625 * a - 3.86| ≤ 0.65 := by
  intro m₀ m₂ J
  have hp : 0 < 2 * A := by linarith only [ha]
  have hl : -0.10 ≤ m₀ / (2 * A) := by
    rw [le_div_iff₀ hp]
    unfold m₀
    linarith only [ha, hv']
  have hu : m₀ / (2 * A) ≤ 0.18 := by
    rw [div_le_iff₀ hp]
    unfold m₀
    linarith only [ha, hv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold m₀
    rw [abs_le]
    constructor <;> linarith only [hv, hv']
  · unfold J m₂
    linarith only [ha, hu]
  · unfold J m₂
    linarith only [ha', hl]
  intro a ha₀ ha₁
  have hd : 0 < a + A := by linarith only [ha₀, ha]
  have hd' : 0 ≤ a + A - 1.8 := by linarith only [ha₀, ha]
  rw [abs_le]
  constructor
  · have h : 3.21 - 2.660625 * a ≤ m₂ / (a + A) := by
      rw [le_div_iff₀ hd]
      unfold m₂
      linarith only [ha₀, ha', mul_nonneg (sub_nonneg.mpr ha₀) hd']
    linarith only [h]
  · have h : m₂ / (a + A) ≤ 4.51 - 2.660625 * a := by
      rw [div_le_iff₀ hd]
      unfold m₂
      linarith only [ha₁, ha, mul_nonneg (sub_nonneg.mpr ha₁) hd']
    linarith only [h]

end HarmonicMap
