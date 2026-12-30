module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Two square completions for the mean

III.1.25, `main.tex` lines 10084–10103. In (MB1) use c to absorb
the mixed spread term and σ for the mixed mean term. Apply the
moment estimates only to the remaining nonnegative coefficients.
-/

public section

namespace HarmonicMap

/-- **(MB2)** The two-parameter estimate for the mean and moments. -/
theorem self_mb_two {s v ℓ Q B W p b σ c : ℝ} (hs : 0 < s) (hv : 0 ≤ v)
    (_hl : 0 ≤ ℓ) (hQ : 0 ≤ Q) (hQ' : Q ≤ 0.044) (hB : 0 ≤ B) (_hB' : B ≤ 0.010)
    (hW : 0 ≤ W) (hp : p ^ 2 ≤ 17 * s * v) (hb : 3 / 16 * b ^ 2 ≤ s * Q)
    (hσ : 1.24 ≤ σ) (hc : 0 < c) (hc' : c ≤ 0.3868)
    (hC : 0 ≤ 1.305 - 0.014652 / c - 1.381 / σ + 2.41 * ℓ)
    (hmb : 0.43 * v + 0.063 * ℓ + (1.32 - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * Q +
      (11.36 - 23.60 * Q + 12.98 * B) * B + 1.12 * W - 0.334 * Q ^ 2 -
      2.35 * Real.sqrt (B * (Q + W)) < 0.03856) :
    (10.32 - σ) * (s * B) + (0.3868 - c) / 17 * p ^ 2 + 0.063 * (s * ℓ) +
      3 / 16 * (1.305 - 0.014652 / c - 1.381 / σ + 2.41 * ℓ) * b ^ 2 < 0.03856 * s := by
  have hσ₀ : 0 < σ := by linarith only [hσ]
  have hq₂ := mul_le_mul_of_nonneg_right hQ' hQ
  have hspread : 1.154 * Real.sqrt v * Q ≤ c * v + 0.014652 / c * Q := by
    apply le_of_mul_le_mul_left _ hc
    rw [mul_add, ← mul_assoc c (0.014652 / c), mul_div_cancel₀ _ hc.ne']
    linarith only [sq_nonneg (c * Real.sqrt v - 0.577 * Q),
      congrArg (fun t : ℝ => c ^ 2 * t) (Real.sq_sqrt hv), sq_nonneg Q, hq₂]
  have hmean : 2.35 * Real.sqrt (B * (Q + W)) ≤ σ * B + 1.381 / σ * (Q + W) := by
    apply le_of_mul_le_mul_left _ hσ₀
    rw [Real.sqrt_mul hB, mul_add σ (σ * B), ← mul_assoc σ (1.381 / σ),
      mul_div_cancel₀ _ hσ₀.ne']
    linarith only [sq_nonneg (σ * Real.sqrt B - 1.175 * Real.sqrt (Q + W)),
      congrArg (fun t : ℝ => σ ^ 2 * t) (Real.sq_sqrt hB),
      Real.sq_sqrt (add_nonneg hQ hW), hQ, hW]
  have hr : 1.381 / σ ≤ 1.12 := (div_le_iff₀ hσ₀).mpr (by linarith only [hσ])
  have hm : (10.32 - σ) * B + (0.3868 - c) * v + 0.063 * ℓ +
      (1.305 - 0.014652 / c - 1.381 / σ + 2.41 * ℓ) * Q < 0.03856 := by
    linarith only [hmb, hspread, hmean, mul_le_mul_of_nonneg_right hr hW, hv, hQ, hB,
      sq_nonneg B, hq₂, mul_le_mul_of_nonneg_right hQ' hv, mul_le_mul_of_nonneg_right hQ' hB]
  linarith only [mul_lt_mul_of_pos_right hm hs, mul_le_mul_of_nonneg_left hb hC,
    mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hc')]

end HarmonicMap
