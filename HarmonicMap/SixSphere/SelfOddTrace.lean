module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the trace of the strong block

III.3B.1, `main.tex` lines 12163–12193. The ordinary squared norm
splits into its trace-free and scalar parts. In the weighted sum the
scalar part vanishes, leaving the mixed pairing in the first block
of (3B.1).
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Ordinary and trace-free weighted row norms after removing the trace. -/
theorem self_odd_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Fin 6 → Fin 6 → E) (z : E) (ht : (∑ i, A i i) + z = 0)
    (δ : Fin 6 → ℝ) (hd : ∑ i, δ i = 0) :
    let B := fun i j => A i j + (if i = j then (6 : ℝ)⁻¹ • z else 0)
    (∑ i, ∑ j, ‖A i j‖ ^ 2) = (∑ i, ∑ j, ‖B i j‖ ^ 2) + ‖z‖ ^ 2 / 6 ∧
    (∑ i, δ i * (∑ j, ‖A i j‖ ^ 2)) =
      (∑ i, δ i * (∑ j, ‖B i j‖ ^ 2)) - (∑ i, δ i * ⟪B i i, z⟫) / 3 := by
  intro B
  have htr : ∑ i, ⟪B i i, z⟫ = 0 := by
    have h := congrArg (fun v => (⟪v, z⟫ : ℝ)) ht
    simp only [inner_add_left, sum_inner, inner_zero_left] at h
    simp only [B, ite_true, inner_add_left, real_inner_smul_left, sum_add_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [h]
  have hrow (i) : (∑ j, ‖A i j‖ ^ 2) =
      (∑ j, ‖B i j‖ ^ 2) + (‖z‖ ^ 2 / 36 - ⟪B i i, z⟫ / 3) := by
    have he (j) : ‖A i j‖ ^ 2 = ‖B i j‖ ^ 2 +
        if i = j then ‖z‖ ^ 2 / 36 - ⟪B i i, z⟫ / 3 else 0 := by
      by_cases h : i = j
      · subst j
        simp only [B, ite_true, norm_add_sq_real, real_inner_smul_right, inner_add_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs]
        ring
      · simp [B, h]
    simp only [he, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  constructor
  · simp only [hrow, sum_add_distrib, sum_sub_distrib, ← sum_div, htr, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · simp only [hrow, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      hd, ← mul_div_assoc, ← sum_div]
    ring

end HarmonicMap
