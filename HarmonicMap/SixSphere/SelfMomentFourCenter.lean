module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Translating the cubic residual

III.3E.3, `main.tex` lines 13235–13259. Subtract the two centers
from the full row, then use the orthogonal angular-one coordinates
and reflection parity to compute the residual norm.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem moment_four_orthogonal (U : Fin 6 → H)
    (hu : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0) (Y : H) :
    let a := fun j => ⟪U j, Y⟫
    ‖Y‖ ^ 2 = (∑ j, a j ^ 2) + ‖Y - ∑ j, a j • U j‖ ^ 2 := by
  intro a
  let A := ∑ j, a j • U j
  have ha : ⟪Y, A⟫ = ∑ j, a j ^ 2 := by
    rw [real_inner_comm]
    simp only [A, sum_inner, real_inner_smul_left, a, sq]
  have he : ‖A‖ ^ 2 = ∑ j, a j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [A, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, hu, mul_ite,
      mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, sq]
  change _ = _ + ‖Y - A‖ ^ 2
  rw [norm_sub_sq_real, ha, he]
  ring

/-- Exact norm of a translated row, with the reflection-odd part restored. -/
theorem self_moment_four_center {T : H →ₗᵢ[ℝ] H} {U : Fin 6 → H}
    (hu : ∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0)
    (ht : ∀ j, T (U j) = U j) {E O F : H} (he : T E = E) (ho : T O = -O)
    (hf : T F = F) (hp : ∀ j, ⟪U j, F⟫ = 0)
    (i : Fin 6) (b c D : ℝ) :
    let A := fun j => ⟪U j, E⟫
    let Z := E - ∑ j, A j • U j
    let Y := E + O - (b - c) • U i - D⁻¹ • F
    ‖Y‖ ^ 2 = (∑ j, (A j - (if i = j then b else 0) + (if i = j then c else 0)) ^ 2) +
      ‖Z - D⁻¹ • F‖ ^ 2 + ‖O‖ ^ 2 := by
  intro A Z Y
  let V := E - (b - c) • U i - D⁻¹ • F
  have hv : T V = V := by simp only [V, map_sub, map_smul, he, ht, hf]
  have h₀ := T.inner_map_map V O
  rw [hv, ho, inner_neg_right] at h₀
  have h₁ : ‖Y‖ ^ 2 = ‖V‖ ^ 2 + ‖O‖ ^ 2 := by
    rw [show Y = V + O by unfold Y V; abel, norm_add_sq_real]
    linarith only [h₀]
  have h₂ (j) : ⟪U j, V⟫ = A j - (if i = j then b - c else 0) := by
    simp only [V, inner_sub_right, real_inner_smul_right, hu, hp, mul_zero,
      sub_zero, A, eq_comm (a := j) (b := i), mul_ite, mul_one]
  have h₃ : V - ∑ j, ⟪U j, V⟫ • U j = Z - D⁻¹ • F := by
    simp only [h₂, sub_smul, sum_sub_distrib, ite_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]
    unfold V Z
    rw [sub_smul]
    abel
  rw [h₁, moment_four_orthogonal U hu V, h₃]
  refine congrArg (fun t => t + ‖Z - D⁻¹ • F‖ ^ 2 + ‖O‖ ^ 2) (sum_congr rfl fun j _ => ?_)
  dsimp only
  rw [h₂]
  split_ifs <;> ring

end HarmonicMap
