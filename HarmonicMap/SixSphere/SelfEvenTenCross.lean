module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Mixed scalar cost on the strong diagonal

III.3C.4, `main.tex` lines 12683–12714. Use uniform bounds on the
two coefficients, retaining a factor of m in both centered moments.
The resulting estimate includes zero spread.
-/

public section

namespace HarmonicMap

private theorem even_ten_cross_coeff {m d q : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hd : 38.18 ≤ d) (hd' : d ≤ 41.34) (hq : 49.47 ≤ q) (hq' : q ≤ 49.48) :
    let K := 27.636 + 20.5 * m
    let w : ℝ := 4 / 143 - 2 / 63 + 16 / 847
    let h' : ℝ := 24 / 143 - 16 / 121
    |-(12.293 + 72 / 11) + (7 * w + h' / 3) * d * q / K| ≤ 12.04 ∧
      |h' * q ^ 2 / K| ≤ 3.16 := by
  intro K w h'
  have hK : 0 < K := by unfold K; positivity
  have hd₀ : 0 ≤ d := by linarith only [hd]
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have h₁ : 6.80 ≤ (7 * w + h' / 3) * d * q / K := by
    rw [le_div_iff₀ hK]
    unfold w h' K
    linarith only [hm', mul_le_mul hd hq (by norm_num : (0 : ℝ) ≤ 49.47) hd₀]
  have h₂ : (7 * w + h' / 3) * d * q / K ≤ 10 := by
    rw [div_le_iff₀ hK]
    unfold w h' K
    linarith only [hm, mul_le_mul hd' hq' hq₀ (by norm_num : (0 : ℝ) ≤ 41.34)]
  refine ⟨abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩, ?_⟩
  have hh : 0 ≤ h' := by unfold h'; norm_num
  rw [abs_of_nonneg (div_nonneg (mul_nonneg hh (sq_nonneg q)) hK.le), div_le_iff₀ hK]
  unfold h' K
  linarith only [hm, pow_le_pow_left₀ hq₀ hq' 2]

/-- Scalar cross term for a zonal coefficient normalized by the square root of 42. -/
theorem self_even_ten_cross {m d q B s t : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hd : 38.18 ≤ d) (hd' : d ≤ 41.34) (hq : 49.47 ≤ q) (hq' : q ≤ 49.48)
    (hB : 0 ≤ B) (hs : |s| ≤ Real.sqrt 7 * m * B)
    (ht : |t| ≤ Real.sqrt (5 / 9) * (7 * m ^ 2) * B) :
    let K := 27.636 + 20.5 * m
    let w : ℝ := 4 / 143 - 2 / 63 + 16 / 847
    let h' : ℝ := 24 / 143 - 16 / 121
    |(-(12.293 + 72 / 11) + (7 * w + h' / 3) * d * q / K) * s + h' * q ^ 2 / K * t| ≤
      1.35 * Real.sqrt 42 * (m / 0.243) * B := by
  intro K w h'
  obtain ⟨h₁, h₂⟩ := even_ten_cross_coeff hm hm' hd hd' hq hq'
  have h₇ : Real.sqrt 7 ≤ 2.646 := Real.sqrt_le_iff.mpr (by norm_num)
  have h₅ : Real.sqrt (5 / 9) ≤ 0.746 := Real.sqrt_le_iff.mpr (by norm_num)
  have h₄₂ : 6.48 ≤ Real.sqrt 42 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs' := hs.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₇ hm) hB)
  have ht' := ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₅ (show 0 ≤ 7 * m ^ 2 by positivity)) hB)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  refine (add_le_add (mul_le_mul h₁ hs' (abs_nonneg _) (by norm_num))
    (mul_le_mul h₂ ht' (abs_nonneg _) (by norm_num))).trans ?_
  rw [show (0.243 : ℝ) = 243 / 1000 by norm_num, div_div_eq_mul_div]
  have hp := mul_nonneg hm hB
  linarith only [mul_le_mul_of_nonneg_right h₄₂ hp, mul_le_mul_of_nonneg_right hm' hp, hp]

end HarmonicMap
