module

public import HarmonicMap.Defs.SelfMode
public import HarmonicMap.SixSphere.SelfLALadder
import Mathlib.Tactic.Linarith

/-!
# Axial pairing at angular degree two

III.6A.5 of `main.tex`, (EC5). Summing the polarized ladder identity
in the coordinate directions gives the axial contribution to the first column.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)

private theorem lb_step (i : ℕ) (a b : 𝔽) (φ ψ : 𝓛) :
    ⟪dirStep 5 i a φ, dirStep 5 i b ψ⟫ =
      ⟪dirStep 5 i a φ, sphereMul 5 b ψ⟫ := by
  rw [real_inner_comm, inner_dirStep_left i b ψ (dirStep_mem i a φ),
    ← sphereMul_symm, real_inner_comm]

/-- The axial coordinate pairs through the two scalar steps and the lower product. -/
theorem self_lb_axial (a : 𝔽) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 2)
    {y : 𝓑} (hy : ∀ k, y k ∈ sphericalHarmonic 5 2) :
    ⟪φ, selfModeAxis a y⟫ = 10 * ⟪dirStep 5 3 a φ, selfModeContract y⟫ +
      2 * ⟪dirStep 5 1 a φ, selfModeContract y⟫ -
      8 * selfModeProduct a (fun k => degreeStep 5 1 k φ) y := by
  simp only [selfModeAxis, selfModeContract, selfModeProduct, inner_sum,
    real_inner_smul_right, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  have h := self_la_ladder 1 a (EuclideanSpace.single k 1) hφ (hy k)
  simp only [Nat.cast_one, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    lb_step] at h
  rw [dirStep_single] at h
  rw [sphereMul_symm]
  linarith only [h]

end HarmonicMap
