module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The strong first angular harmonic at opposite heights

III.4G.1 and III.4G.3 of `main.tex`. Use Cauchy on each strong
array and then on the two heights. Completing the square without
dividing by the strong cost also covers its zero value.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

private theorem wg_pair_single {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B : Fin 6 → V) (E : V) (j : 𝔽) (a : ℝ) :
    62.5 * a * ⟪E, ∑ i, (j i : ℝ) • B i⟫ ≤
      62.5 * ‖j‖ * |a| * ‖E‖ * Real.sqrt (∑ i, ‖B i‖ ^ 2) := by
  have hn : ‖∑ i, j i • B i‖ ≤ ‖j‖ * Real.sqrt (∑ i, ‖B i‖ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_smul]
    have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun i => ‖j i‖) (fun i => ‖B i‖)
    rw [← EuclideanSpace.norm_sq_eq j, Real.sqrt_sq (norm_nonneg _)] at h
    exact h
  rw [← real_inner_smul_left]
  refine (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans_eq ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 62.5)]
  ring

private theorem wg_pair_scalar (a b x y h C : ℝ) (hh : 0 ≤ h) (hc : 0 ≤ C)
    (hx : (a ^ 2 + b ^ 2) / 2 ≤ 4 * h * C) :
    (a * x + b * y) / 2 ≤ h * ((x ^ 2 + y ^ 2) / 2) + C := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [sq_nonneg (a * y - b * x), sq_nonneg (h * ((x ^ 2 + y ^ 2) / 2) - C),
    mul_le_mul_of_nonneg_right hx (add_nonneg (sq_nonneg x) (sq_nonneg y))]

/-- A common quadratic budget for the two weak coefficients pays for both pairings. -/
theorem self_wg_pair {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (B D : Fin 6 → V) (E O : V) (j : 𝔽) (a w h C : ℝ) (hh : 0 ≤ h) (hc : 0 ≤ C)
    (hx : (62.5 * ‖j‖) ^ 2 *
      (((a - w) ^ 2 * ‖E + O‖ ^ 2 + (-a - w) ^ 2 * ‖O - E‖ ^ 2) / 2) ≤ 4 * h * C) :
    (62.5 * (a - w) * ⟪E + O, ∑ i, (j i : ℝ) • B i⟫ +
      62.5 * (-a - w) * ⟪O - E, ∑ i, (j i : ℝ) • D i⟫) / 2 ≤
      h * (((∑ i, ‖B i‖ ^ 2) + ∑ i, ‖D i‖ ^ 2) / 2) + C := by
  have hb := wg_pair_single B (E + O) j (a - w)
  have hd := wg_pair_single D (O - E) j (-a - w)
  refine (div_le_div_of_nonneg_right (add_le_add hb hd) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  have hs := wg_pair_scalar (62.5 * ‖j‖ * |a - w| * ‖E + O‖)
    (62.5 * ‖j‖ * |-a - w| * ‖O - E‖) (Real.sqrt (∑ i, ‖B i‖ ^ 2))
    (Real.sqrt (∑ i, ‖D i‖ ^ 2)) h C hh hc (by
      simp only [mul_pow, sq_abs]
      linarith only [hx])
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _),
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)] at hs
  exact hs

end HarmonicMap
