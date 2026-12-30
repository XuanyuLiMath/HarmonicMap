module

public import Mathlib.Analysis.Real.Sqrt
public import HarmonicMap.SixSphere.SelfMultiplierFourth
import HarmonicMap.SixSphere.SelfG19Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cubic spread in the strong axes

III.3A, `main.tex` lines 12069–12077. The trace-free condition allows
centering the squares before applying Cauchy–Schwarz to the cubic sum.
The ratio is zero at zero variance.
-/

open Finset

public section

namespace HarmonicMap

/-- Fourth moments, centered squares, and the normalized cubic spread. -/
theorem self_re_eta {δ : Fin 6 → ℝ} {v : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (hv' : v < 0.059) :
    let η := (∑ i, δ i ^ 3) / (7 * v)
    (∑ i, δ i ^ 4) ≤ 13 / 18 * (7 * v) ^ 2 ∧
      (∑ i, (δ i ^ 2 - 7 * v / 6) ^ 2) ≤ 5 / 9 * (7 * v) ^ 2 ∧
      |η| ≤ Real.sqrt (35 / 9) * Real.sqrt v ∧ |η| < 0.48 := by
  intro η
  have h₀ : 0 ≤ v := by
    have hs : 0 ≤ ∑ i, δ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hs, hv]
  have h₄ : (∑ i, δ i ^ 4) ≤ 13 / 18 * (7 * v) ^ 2 := by
    rw [← hv]
    exact (self_multiplier_fourth δ hδ).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  have hc : (∑ i, (δ i ^ 2 - 7 * v / 6) ^ 2) ≤ 5 / 9 * (7 * v) ^ 2 := by
    rw [← hv]
    exact self_g_nineteen_fourth hδ
  have he : ∑ i, δ i * (δ i ^ 2 - 7 * v / 6) = ∑ i, δ i ^ 3 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hδ, zero_mul, sub_zero]
    exact sum_congr rfl fun i _ => by ring
  have hcs := (sum_mul_sq_le_sq_mul_sq univ δ (fun i => δ i ^ 2 - 7 * v / 6)).trans
    (mul_le_mul_of_nonneg_left hc (sum_nonneg fun _ _ => sq_nonneg _))
  rw [he, hv] at hcs
  have hη : η ^ 2 ≤ 35 / 9 * v := by
    rcases h₀.eq_or_lt with hz | hp
    · subst v
      simp [η]
    unfold η
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith only [hcs]
  refine ⟨h₄, hc, ?_, abs_lt_of_sq_lt_sq (by linarith only [hη, hv']) (by norm_num)⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 35 / 9), Real.sq_sqrt h₀]
  exact hη

end HarmonicMap
