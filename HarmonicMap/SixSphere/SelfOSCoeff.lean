module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The symmetric row of the odd pairing

III.5F.1 of `main.tex`. After the derivative shift by half the height,
the two entries from (OC5) have denominators 12 and 12√14.
-/

public section

namespace HarmonicMap

/-- Uniform bounds on the shifted coefficient and the derivative coefficient of (OS). -/
theorem self_os_coeff {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let Cb := 109.2275 + 56.813025 * s - 319.43935 * s ^ 2 + 0.406725 * s ^ 3
    let Cv := -49.6 + 59.28375 * s - 83.72075 * s ^ 2 - 0.2805 * s ^ 3
    (Cb ^ 2 + Cv ^ 2 / 14) / 144 ≤ 170 ∧
      ((2 * (19 - 6 * s)) ^ 2 + 32 ^ 2 / 14) / 144 ≤ 10.55 ∧
      (0.009 : ℝ) * (170 / 1.73 + 10.55 / 2.4) < 1 := by
  intro s Cb Cv
  have hs : 0 ≤ s := sq_nonneg _
  have hs' : s ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hr hr' 2
  have h₂ : s ^ 2 ≤ s := by simpa only [sq, mul_one] using mul_le_mul_of_nonneg_left hs' hs
  have h₃ : s ^ 3 ≤ s ^ 2 := by
    simpa only [pow_succ s 2, mul_one] using mul_le_mul_of_nonneg_left hs' (sq_nonneg s)
  have hb : |Cb| ≤ 153.5 := by
    unfold Cb
    apply abs_le.mpr
    constructor
    · linarith only [hs', h₂, pow_nonneg hs 3]
    · linarith only [hs, h₃, sq_nonneg s, sq_nonneg (s - 0.3)]
  have hv : |Cv| ≤ 75 := by
    unfold Cv
    apply abs_le.mpr
    constructor
    · linarith only [hs', h₂, h₃]
    · linarith only [hs', sq_nonneg s, pow_nonneg hs 3]
  refine ⟨?_, ?_, by norm_num⟩
  · have hB := pow_le_pow_left₀ (abs_nonneg _) hb 2
    have hV := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at hB hV
    linarith only [hB, hV]
  · linarith only [hs, h₂]

end HarmonicMap
