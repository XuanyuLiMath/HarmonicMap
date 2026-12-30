module

public import Mathlib.Analysis.Real.Sqrt
import HarmonicMap.SixSphere.SelfXOPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quadratic multiplier costs in the first three angular degrees

III.4E.1, `main.tex` lines 15124–15149. Complete each pairing in
(2C.3) against the reserved coefficient two degrees higher. For
degree one keep the factor p in the cost of both terms.
-/

public section

namespace HarmonicMap

private theorem wj_charge {k c q d a : ℝ} (hd : 0 < d) (hq : 0 ≤ q)
    (h : k ^ 2 * q ≤ d * (a - k * c)) (x y : ℝ) :
    k * c * x ^ 2 + 2 * k * Real.sqrt q * x * y ≤ a * x ^ 2 + d * y ^ 2 := by
  have hs : (2 * k * Real.sqrt q) ^ 2 ≤ 4 * d * ((a - k * c) * 1) := by
    rw [mul_pow, Real.sq_sqrt hq]
    linarith only [h]
  linarith only [self_xo_complete hd hs y x]

/-- The diagonal and upward contributions using the reserves at degrees three to five. -/
theorem self_wj_charges {k p : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 7.114 * p)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (x y : ℝ) :
    k * (Real.sqrt 20 / 4) * x ^ 2 + 2 * k * Real.sqrt 1.35 * x * y ≤
      8.62 * p * x ^ 2 + 105 * y ^ 2 ∧
    k * (0.4 * Real.sqrt 20) * x ^ 2 + 2 * k * Real.sqrt 2.4 * x * y ≤
      14 * x ^ 2 + 100 * y ^ 2 ∧
    k * (0.5 * Real.sqrt 20) * x ^ 2 + 2 * k * Real.sqrt (20 / 7) * x * y ≤
      17 * x ^ 2 + 160 * y ^ 2 := by
  have hs : Real.sqrt 20 ≤ 4.473 := (Real.sqrt_le_iff).mpr (by norm_num)
  have h₁ := mul_le_mul hk' hs (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hp)
  have h₂ : k ^ 2 ≤ 50.61 * p := by
    linarith only [pow_le_pow_left₀ hk hk' 2, mul_le_of_le_one_right hp hp', hp]
  refine ⟨wj_charge (by norm_num) (by norm_num) ?_ x y,
    wj_charge (by norm_num) (by norm_num) ?_ x y,
    wj_charge (by norm_num) (by norm_num) ?_ x y⟩
  · linarith only [h₁, h₂, hp]
  · linarith only [h₁, h₂, hp']
  · linarith only [h₁, h₂, hp']

end HarmonicMap
