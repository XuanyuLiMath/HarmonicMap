module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Coefficients of the skew costs on the actual interval

III.3C.4, `main.tex` lines 12716–12813. A quadratic numerator
divided by K is bounded by the secant through zero. The trace
term linear in m uses the smaller denominator at zero, giving
.46 in place of the endpoint value .39 before doubling.
-/

public section

namespace HarmonicMap

private theorem even_ten_rate {m C R : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hr : 0 ≤ R) (hc : C * 0.243 ^ 2 ≤ R * (27.636 + 20.5 * 0.243)) :
    C * m ^ 2 / (27.636 + 20.5 * m) ≤ R * (m / 0.243) := by
  rw [div_le_iff₀ (by positivity), show m / 0.243 = 1000 / 243 * m by
    rw [div_eq_iff (by norm_num)]
    ring]
  have he := mul_le_mul_of_nonneg_right hc (sq_nonneg m)
  have hl := mul_nonneg (mul_nonneg hr hm) (sub_nonneg.mpr hm')
  linarith only [he, hl]

/-- Cost per squared nonzonal norm of the skew square, cost per squared off-diagonal norm of the
pure commutator, and the coefficient of the mixed product of the two norms. -/
theorem self_even_ten_rates {m q : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hq : 0 ≤ q) (hq' : q ≤ 49.48) :
    let K := 27.636 + 20.5 * m
    let h := (176 : ℝ) / 9
    let z := (2 : ℝ) / 63 - 16 / 847
    h ^ 2 * 1.764 * m ^ 2 / K ≤ 1.223 * (m / 0.243) ∧
    2 * h * (2 * q / 121 * 20.41) * m ^ 2 / K ≤ 1.185 * (m / 0.243) ∧
    2 * h * (2 * q / 121 * Real.sqrt 2352 + z * q * Real.sqrt 147) * m ^ 2 / K ≤
      3.39 * (m / 0.243) := by
  intro K h z
  refine ⟨even_ten_rate hm hm' (by norm_num) ?_, even_ten_rate hm hm' (by norm_num) ?_,
    even_ten_rate hm hm' (by norm_num) ?_⟩
  · norm_num [h]
  · unfold h
    linarith only [hq']
  · have h₁ : Real.sqrt 2352 ≤ 48.5 := Real.sqrt_le_iff.mpr (by norm_num)
    have h₂ : Real.sqrt 147 ≤ 12.13 := Real.sqrt_le_iff.mpr (by norm_num)
    unfold h z
    linarith only [hq', mul_le_mul_of_nonneg_left h₁ hq, mul_le_mul_of_nonneg_left h₂ hq]

/-- The zonal and off-diagonal trace term uses the full denominator interval. -/
theorem self_even_ten_trace_rate {m d : ℝ} (hm : 0 ≤ m) (hd : 0 ≤ d) (hd' : d ≤ 41.34) :
    let K := 27.636 + 20.5 * m
    let h := (176 : ℝ) / 9
    let z := (2 : ℝ) / 63 - 16 / 847
    h * z * Real.sqrt (7 / 6) * d * Real.sqrt 21 * m / K ≤ 0.46 * (m / 0.243) := by
  intro K h z
  have ha : Real.sqrt (7 / 6) * Real.sqrt 21 ≤ 4.95 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7 / 6)]
    exact Real.sqrt_le_iff.mpr (by norm_num)
  have hb := mul_le_mul_of_nonneg_right ha (mul_nonneg hd hm)
  unfold h z K
  rw [div_le_iff₀ (by positivity), show m / 0.243 = 1000 / 243 * m by
    rw [div_eq_iff (by norm_num)]
    ring]
  linarith only [hb, mul_le_mul_of_nonneg_right hd' hm, hm, sq_nonneg m]

/-- The cross term in the skew square before doubling. -/
theorem self_even_ten_skew_rate {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243) :
    let K := 27.636 + 20.5 * m
    let h := (176 : ℝ) / 9
    h ^ 2 * 0.095 * m ^ 2 / K ≤ 0.068 * (m / 0.243) := by
  intro K h
  exact even_ten_rate hm hm' (by norm_num) (by norm_num [h])

end HarmonicMap
