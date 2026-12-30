module

public import HarmonicMap.SixSphere.SelfOddCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Reserve for each strong target in (RE6)

III.3B.3, `main.tex` lines 12261–12308. The cost with denominator
48 applies to the entire cubic. Only the remaining angular-three
mass needs the extra cost with denominator 36.87.
-/

public section

namespace HarmonicMap

/-- Keep the source-weighted angular-one mass `Y` with its sign.
The parameter `t` is the deviation of the target coordinate. -/
theorem self_odd_strong_scalar {q m t a b Y : ℝ} (hm : 0 ≤ m) (hv : m ^ 2 < 0.059)
    (ht : |t| < 0.587) (ht₂ : t ^ 2 ≤ 35 * m ^ 2 / 6)
    (he : q ≤ 2.39 * a ^ 2 - 38 / 13 * Y + 2 * 2.61 * m * a * b +
      (20.1 * m - 0.757) * b ^ 2) :
    let v := m ^ 2
    let G := 63 * 5 * 4 / (2 * 13 * 15 : ℝ)
    let h := 16 * 13 / (9 : ℝ)
    let K := G * (4 * 11.5 ^ 2 / 147 + 72 * v +
      2 / 3 * h ^ 2 * (v / 6 + t ^ 2 / 7))
    let d := 15.36 - 12.9 * v
    let D := 16.70 - 20.1 * m - 37.7 * v
    q + (K / 48 * (a ^ 2 + b ^ 2) + (1 / 36.87 - 1 / 48) * K * b ^ 2) +
      ((d - 3.44 * t ^ 2) * a ^ 2 + 38 / 13 * Y + D * b ^ 2) ≤
        18 * (a ^ 2 + b ^ 2) := by
  intro v G h K d D
  have hm' : m ≤ 0.243 := le_of_sq_le_sq (by linarith only [hv]) (by norm_num)
  obtain ⟨-, h₁, h₂, -, -, h₃, h₄, -⟩ :=
    self_odd_costs hm hm' (sq_nonneg m) hv ht (ε := 0) (by norm_num)
  change K / 48 ≤ 0.243 + 8.9 * v + 3.44 * t ^ 2 at h₁
  have hK : K / 36.87 ≤ 0.317 + 37.7 * v := by
    refine le_trans ?_ h₂
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by unfold G; norm_num)
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (by unfold h; norm_num)
    unfold v
    linarith only [ht₂]
  have hA : d - 3.44 * t ^ 2 ≤ 18 - 2.39 - K / 48 - 4 * v := by
    change d + 38 / 13 * 0 - 3.44 * t ^ 2 ≤
      18 - (2.39 - 38 / 13 * 0) - (0.243 + 8.9 * v + 3.44 * t ^ 2) - 4 * v at h₄
    linarith only [h₁, h₄]
  have hB : D ≤ 18 - (20.1 * m - 0.757) - K / 36.87 - 1.71 := by
    change D ≤ 18 - (20.1 * m - 0.757) - (0.317 + 37.7 * v) - 1.71 at h₃
    linarith only [hK, h₃]
  have hM : 2 * 2.61 * m * a * b ≤ 4 * v * a ^ 2 + 1.71 * b ^ 2 :=
    self_odd_mixed m a b
  rw [show (36.87 : ℝ) = 3687 / 100 by norm_num] at hB ⊢
  linear_combination he + hM + a ^ 2 * hA + b ^ 2 * hB

end HarmonicMap
