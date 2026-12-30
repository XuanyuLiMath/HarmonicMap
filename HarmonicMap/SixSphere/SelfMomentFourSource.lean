module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Retaining the angular-three part of the cubic

III.3E.3, `main.tex` lines 13223–13258. Complete the square
at the true angular-three coefficient and retain the translated
norm for the moment comparison.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Exact strong cubic pairing, including the displaced residual. -/
theorem self_moment_four_source {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V P : Fin 7 → E) (U F : Fin 6 → E) (b : Fin 6 → ℝ) (c : ℝ)
    {D : ℝ} (hD : 0 < D) (hz : V (Fin.last 6) = 0)
    (hp : ∀ i : Fin 6, P i.castSucc = (c * b i) • U i + F i)
    (ho : ∀ i j, ⟪U j, F i⟫ = 0) :
    let a := fun i j => ⟪U j, V i⟫
    let R := fun i => V i - ∑ j, a i j • U j
    2 * (∑ r, ⟪P r, V r⟫) +
      D * (∑ i : Fin 6, ‖R i.castSucc - D⁻¹ • F i‖ ^ 2) =
      2 * (∑ i : Fin 6, c * b i * a i.castSucc i) +
      (∑ i : Fin 6, D * ‖R i.castSucc‖ ^ 2) + (∑ i, ‖F i‖ ^ 2) / D := by
  intro a R
  rw [Fin.sum_univ_castSucc (n := 6), hz, inner_zero_right, add_zero, mul_sum, mul_sum,
    mul_sum, sum_div, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hF : ⟪R i.castSucc, F i⟫ = ⟪V i.castSucc, F i⟫ := by
    simp only [R, inner_sub_left, sum_inner, real_inner_smul_left, ho, mul_zero,
      sum_const_zero, sub_zero]
  have hq : 2 * ⟪R i.castSucc, F i⟫ + D * ‖R i.castSucc - D⁻¹ • F i‖ ^ 2 =
      D * ‖R i.castSucc‖ ^ 2 + ‖F i‖ ^ 2 / D := by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hD)]
    field_simp
    ring
  rw [hp, inner_add_left, real_inner_smul_left, real_inner_comm (V i.castSucc) (F i), ← hF]
  unfold a
  linarith only [hq]

end HarmonicMap
