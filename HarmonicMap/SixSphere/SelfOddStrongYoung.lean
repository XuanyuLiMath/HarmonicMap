module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Splitting the degree-five pairing by angular degree

III.3B.3, `main.tex` lines 12273–12289, in the proof of (RE12).
The full round degree H has denominator 48. Only the angular-five
subspace K needs the extra cost for denominator 36.87, and there the
pairings depend only on the contribution R from angular degree three.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Young's inequality with a smaller denominator on the angular-five subspace. -/
theorem self_odd_strong_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H K : Submodule ℝ E) [H.HasOrthogonalProjection] [K.HasOrthogonalProjection]
    (hK : K ≤ H) (F R W : E) (hw : W ∈ H) (hz : ∀ ψ ∈ K, ⟪F, ψ⟫ = ⟪R, ψ⟫) :
    2 * ⟪F, W⟫ ≤ ‖H.starProjection F‖ ^ 2 / 48 +
      (1 / 36.87 - 1 / 48) * ‖H.starProjection R‖ ^ 2 +
      48 * ‖W‖ ^ 2 - (48 - 36.87) * ‖K.starProjection W‖ ^ 2 := by
  have hp {P : Submodule ℝ E} [P.HasOrthogonalProjection] (x : E) {y : E} (hy : y ∈ P) :
      ⟪P.starProjection x, y⟫ = ⟪x, y⟫ := by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hy]
  let X := H.starProjection F
  have he : K.starProjection X = K.starProjection (H.starProjection R) := by
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (K.starProjection_apply_mem _) ?_
    intro ψ hψ
    unfold X
    rw [inner_sub_left, hp F (hK hψ), hp (H.starProjection R) hψ, hp R (hK hψ), hz ψ hψ,
      sub_self]
  have hn : ‖K.starProjection X‖ ^ 2 ≤ ‖H.starProjection R‖ ^ 2 := by
    rw [he]
    exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le _) 2
  have hpair : ⟪F, W⟫ = ⟪K.starProjection X, K.starProjection W⟫ +
      ⟪Kᗮ.starProjection X, Kᗮ.starProjection W⟫ := by
    rw [hp X (K.starProjection_apply_mem W), hp X (Kᗮ.starProjection_apply_mem W),
      ← inner_add_right, Submodule.starProjection_add_starProjection_orthogonal]
    exact (hp F hw).symm
  have h₁ (x y : E) : 2 * ⟪x, y⟫ ≤ 100 / 3687 * ‖x‖ ^ 2 + 3687 / 100 * ‖y‖ ^ 2 := by
    linarith only [real_inner_le_norm x y, sq_nonneg (100 * ‖x‖ - 3687 * ‖y‖)]
  have h₂ (x y : E) : 2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 / 48 + 48 * ‖y‖ ^ 2 := by
    linarith only [real_inner_le_norm x y, sq_nonneg (‖x‖ - 48 * ‖y‖)]
  rw [hpair, show H.starProjection F = X from rfl,
    show (1 : ℝ) / 36.87 = 100 / 3687 by norm_num,
    show (36.87 : ℝ) = 3687 / 100 by norm_num]
  linarith only [hn, K.norm_sq_eq_add_norm_sq_starProjection X,
    K.norm_sq_eq_add_norm_sq_starProjection W, h₁ (K.starProjection X) (K.starProjection W),
    h₂ (Kᗮ.starProjection X) (Kᗮ.starProjection W)]

end HarmonicMap
