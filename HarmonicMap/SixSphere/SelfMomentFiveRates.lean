module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The price of both displaced cubic squares

III.3E.3, `main.tex` lines 13258–13280, (M.5). At w = 1/46.72
keep the signed η coefficient together before taking its absolute
value. This includes zero spread.
-/

public section

namespace HarmonicMap

/-- Bound the coefficient of the strong spread in (FI4). -/
theorem self_moment_five_rate {v p D η : ℝ} (hv : 0 ≤ v)
    (hp : p ^ 2 ≤ 17 * v) (hD : 10 ≤ D) (hD' : D ≤ 16.70) (hη : |η| ≤ 0.48) :
    let w : ℝ := 1 / 46.72
    (-2.836) + 18.8 * w + (0.708 + 6.72 * p ^ 2) / D +
      (0.037 + 8.4 * w - 2.788 / D) * η + 0.0002 ≤ -(2.33 - 11.43 * v) := by
  intro w
  have hd : 0 < D := lt_of_lt_of_le (by norm_num) hD
  have h₁ : (0.708 + 6.72 * p ^ 2) / D ≤ 0.0708 + 11.43 * v := by
    rw [div_le_iff₀ hd]
    linarith only [hp, hv, hD, mul_le_mul_of_nonneg_left hD hv]
  have h₂ : |0.037 + 8.4 * w - 2.788 / D| ≤ 0.063 := by
    have hlo : 0.166 ≤ 2.788 / D := (le_div_iff₀ hd).mpr (by linarith only [hD'])
    have hhi : 2.788 / D ≤ 0.2788 := (div_le_iff₀ hd).mpr (by linarith only [hD])
    unfold w
    rw [show (1 : ℝ) / 46.72 = 25 / 1168 by norm_num]
    rw [abs_le]
    constructor <;> linarith only [hlo, hhi]
  have h₃ := mul_le_mul h₂ hη (abs_nonneg η) (by norm_num)
  rw [← abs_mul] at h₃
  unfold w at h₃ ⊢
  rw [show (1 : ℝ) / 46.72 = 25 / 1168 by norm_num] at h₃ ⊢
  linarith only [h₁, (abs_le.mp h₃).2]

/-- Price of the trace component at the same value of w. -/
theorem self_moment_five_trace {s v t : ℝ} (hs : 0 ≤ s) (hv : 0 ≤ v) (hv' : v ≤ 0.059)
    (ht : Real.sqrt s * (0.100 - 2.56 * v) ≤ t / Real.sqrt 6 ∧
      t / Real.sqrt 6 ≤ Real.sqrt s * (0.102 - 1.67 * v)) :
    t ^ 2 / 6 / 46.72 ≤ 0.000223 * s := by
  have h : |t / Real.sqrt 6| ≤ Real.sqrt s * 0.102 := by
    have h₁ := Real.sqrt_nonneg s
    rw [abs_le]
    constructor <;> linarith only [ht.1, ht.2, h₁, mul_nonneg h₁ hv,
      mul_le_mul_of_nonneg_left hv' h₁]
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num), mul_pow, Real.sq_sqrt hs] at he
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 46.72)]
  linarith only [he, hs]

end HarmonicMap
