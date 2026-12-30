module

public import HarmonicMap.Defs.Calculus
import HarmonicMap.Calculus.HomExt

/-!
# Splitting the angular energy into strong and weak coordinates

III.2A, `main.tex` lines 10712–10732. The frame norm identity applies
to each angular derivative of the displacement. Summing over an
orthonormal basis gives the two terms of the angular energy in (W7).
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))

/-- Orthogonal target coordinates preserve smoothness and split the angular energy. -/
theorem self_trial_split {X : 𝔽 → 𝔼} (hX : ContDiffOn ℝ ∞ (homExt X) {0}ᶜ)
    (P : 𝔼 →L[ℝ] 𝔽) (b : 𝔼) (hP : ∀ ξ, ‖ξ‖ ^ 2 = ‖P ξ‖ ^ 2 + ⟪ξ, b⟫ ^ 2) :
    ContDiffOn ℝ ∞ (homExt (fun η => P (X η))) {0}ᶜ ∧
      ContDiffOn ℝ ∞ (homExt (fun η => (⟪X η, b⟫ : ℝ))) {0}ᶜ ∧
      ∀ η ∈ sphere (0 : 𝔽) 1, gradNormSq (homExt X) η =
        gradNormSq (homExt (fun η => P (X η))) η +
          gradNormSq (homExt (fun η => (⟪X η, b⟫ : ℝ))) η := by
  have hb : (fun η => (⟪X η, b⟫ : ℝ)) = fun η => innerSL ℝ b (X η) := by
    funext η
    rw [innerSL_apply_apply, real_inner_comm]
  rw [hb]
  refine ⟨contDiffOn_homExt_CLM_comp P hX, contDiffOn_homExt_CLM_comp (innerSL ℝ b) hX,
    fun η hη => ?_⟩
  have hd : DifferentiableAt ℝ (homExt X) η :=
    (hX.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (ne_of_mem_sphere hη one_ne_zero))
  have dP := P.hasFDerivAt.comp η hd.hasFDerivAt
  have db := (innerSL ℝ b).hasFDerivAt.comp η hd.hasFDerivAt
  change gradNormSq (homExt X) η = gradNormSq (P ∘ homExt X) η +
    gradNormSq ((innerSL ℝ b) ∘ homExt X) η
  simp only [gradNormSq, dP.fderiv, db.fderiv, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm]
  exact hP _

end HarmonicMap
