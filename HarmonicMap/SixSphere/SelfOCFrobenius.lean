module

public import HarmonicMap.Defs.SelfBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Frobenius bound for the quadratic to cubic interaction

III.5D.2 and III.5G.2 of `main.tex`. On the even pair the last
input has half weight and the last output has weight 2/3.
-/

public section

namespace HarmonicMap

private theorem oc_frobenius_scalar (even : Bool) (a b d c e f u v w : ℝ) :
    let δ : ℝ := if even then 0.5 else 0
    let k : ℝ := if even then 2 / 3 else 1
    let l : ℝ := if even then 4 / 3 else 1
    (a * u) ^ 2 + (b * u + c * v) ^ 2 + k * (d * u + e * v + f * w) ^ 2 ≤
      (a ^ 2 + b ^ 2 + c ^ 2 + k * d ^ 2 + k * e ^ 2 + l * f ^ 2) *
        (u ^ 2 + v ^ 2 + w ^ 2 - δ * w ^ 2) := by
  cases even <;> norm_num <;>
    linarith only [sq_nonneg (a * v), sq_nonneg (a * w), sq_nonneg (b * w),
      sq_nonneg (c * w), sq_nonneg (b * v - c * u), sq_nonneg (d * v - e * u),
      sq_nonneg (d * w - f * u), sq_nonneg (e * w - f * v),
      sq_nonneg (d * w - 2 * f * u), sq_nonneg (e * w - 2 * f * v)]

/-- The unscaled block of (5D.1)–(5D.2) and the even block with both weights. -/
theorem self_oc_frobenius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (even : Bool) (a b d c e f : ℝ) (x : Fin 3 → E) :
    let δ : ℝ := if even then 0.5 else 0
    let k : ℝ := if even then 2 / 3 else 1
    let l : ℝ := if even then 4 / 3 else 1
    ‖a • x 0‖ ^ 2 + ‖b • x 0 + c • x 1‖ ^ 2 + k * ‖d • x 0 + e • x 1 + f • x 2‖ ^ 2 ≤
      (a ^ 2 + b ^ 2 + c ^ 2 + k * d ^ 2 + k * e ^ 2 + l * f ^ 2) *
        (selfBlockMass x - δ * ‖x 2‖ ^ 2) := by
  intro δ k l
  have hk : 0 ≤ k := by unfold k; split <;> norm_num
  have h₂ := norm_add_le (b • x 0) (c • x 1)
  have h₃ := (norm_add_le (d • x 0 + e • x 1) (f • x 2)).trans
    (add_le_add (norm_add_le _ _) le_rfl)
  refine le_trans (add_le_add (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h₂ 2))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₃ 2) hk)) ?_
  simp only [norm_smul, Real.norm_eq_abs, selfBlockMass, δ, k, l]
  simpa only [sq_abs] using
    oc_frobenius_scalar even |a| |b| |d| |c| |e| |f| ‖x 0‖ ‖x 1‖ ‖x 2‖

end HarmonicMap
