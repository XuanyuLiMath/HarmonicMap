module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# The strong cubic source in (RE12)

III.3B.3, `main.tex` lines 12325–12370. Keep the diagonal linear
term on the angular-one modes. Orthogonality allows the remaining
source to be paired with the residual before completing the square.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Charge the angular-three source to its residual, retaining the
signed angular-one contribution on all six strong rows. -/
theorem self_odd_strong_source {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V P : Fin 7 → E) (U F : Fin 6 → E) (b : Fin 6 → ℝ) (c : ℝ)
    {D : ℝ} (hD : 0 < D) (hz : V (Fin.last 6) = 0)
    (hp : ∀ i : Fin 6, P i.castSucc = (c * b i) • U i + F i)
    (ho : ∀ i j, ⟪U j, F i⟫ = 0) :
    let a := fun i j => ⟪U j, V i⟫
    let R := fun i => V i - ∑ j, a i j • U j
    2 * (∑ r, ⟪P r, V r⟫) ≤ 2 * (∑ i : Fin 6, c * b i * a i.castSucc i) +
      (∑ i : Fin 6, D * ‖R i.castSucc‖ ^ 2) + (∑ i, ‖F i‖ ^ 2) / D := by
  intro a R
  rw [Fin.sum_univ_castSucc (n := 6), hz, inner_zero_right, add_zero, mul_sum, mul_sum,
    sum_div, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hF : ⟪R i.castSucc, F i⟫ = ⟪V i.castSucc, F i⟫ := by
    simp only [R, inner_sub_left, sum_inner, real_inner_smul_left, ho, mul_zero,
      sum_const_zero, sub_zero]
  have hq : 2 * ⟪R i.castSucc, F i⟫ ≤ D * ‖R i.castSucc‖ ^ 2 + ‖F i‖ ^ 2 / D := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hD]
    have hs := sq_nonneg ‖D • R i.castSucc - F i‖
    rw [norm_sub_sq_real, real_inner_smul_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hD] at hs
    linarith only [hs]
  rw [hp, inner_add_left, real_inner_smul_left, real_inner_comm (V i.castSucc) (F i), ← hF]
  unfold a
  linarith only [hq]

end HarmonicMap
