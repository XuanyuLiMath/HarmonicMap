module

public import HarmonicMap.Defs.SelfLI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constants in the fixed interaction

III.6B.1 and III.6C.2 of `main.tex`. Round the four column estimates once,
then apply the trace bound and the symmetric operator bound.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The absolute value estimate underlying (EV4), including a vanishing high mean. -/
theorem self_li_price {x y u v h p X V M : ℝ}
    (hh : |h| ≤ 0.0203) (hp : 0 ≤ p) (hX : 0 ≤ X) (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hx : |x| ≤ 6.6 * (X * M)) (hy : |y| ≤ 36 * (V * M))
    (hu : |u| ≤ 10.9 * (0.1203 * p * X * M))
    (hv : |v| ≤ 3.1 * (0.1203 * p * V * M)) :
    |-h / 6 * (x + y) + (u + v) / Real.sqrt 6| ≤
      M * ((0.54 * p + 0.025) * X + (0.16 * p + 0.13) * V) := by
  have hs : 2.44 ≤ Real.sqrt 6 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have ht : |-h / 6 * (x + y)| ≤ 0.0203 / 6 * (6.6 * (X * M) + 36 * (V * M)) := by
    rw [abs_mul, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    exact mul_le_mul (div_le_div_of_nonneg_right hh (by norm_num))
      ((abs_add_le x y).trans (add_le_add hx hy)) (abs_nonneg _) (by norm_num)
  have hr : |(u + v) / Real.sqrt 6| ≤
      (10.9 * (0.1203 * p * X * M) + 3.1 * (0.1203 * p * V * M)) / 2.44 := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div₀ (by positivity) ((abs_add_le u v).trans (add_le_add hu hv)) (by norm_num) hs
  refine (abs_add_le _ _).trans ((add_le_add ht hr).trans ?_)
  rw [show (2.44 : ℝ) = 244 / 100 by norm_num, div_div_eq_mul_div]
  linarith only [mul_nonneg hX hM, mul_nonneg hV hM, mul_nonneg (mul_nonneg hp hX) hM,
    mul_nonneg (mul_nonneg hp hV) hM]

end HarmonicMap
