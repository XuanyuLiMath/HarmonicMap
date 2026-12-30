module

public import HarmonicMap.Sphere.Measure
import HarmonicMap.Calculus.HomExt
import HarmonicMap.Calculus.Laplacian
import Mathlib.Tactic.NormNum

/-!
# Contraction of the angular field in (XY1)

III.4C.1, `main.tex` lines 14643–14675. The target projection
contracts both the squared norm and the angular energy. The latter
follows by applying the same contraction to each directional derivative.
-/

open MeasureTheory Metric
open scoped ContDiff

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- A contraction decreases the angular squared norm of a continuous field. -/
theorem self_xy_one_project_norm {X : 𝔽 → 𝔼} (hX : Continuous fun η : 𝕋 => X η)
    (P : 𝔼 →L[ℝ] 𝔽) (hp : ∀ ξ, ‖P ξ‖ ≤ ‖ξ‖) :
    (∫ η : 𝕋, ‖P (X η)‖ ^ 2 ∂σ) ≤ ∫ η : 𝕋, ‖X η‖ ^ 2 ∂σ :=
  integral_mono (integrable_sphere_of_continuous 5 _ ((P.continuous.comp hX).norm.pow 2))
    (integrable_sphere_of_continuous 5 _ (hX.norm.pow 2))
    fun η => pow_le_pow_left₀ (norm_nonneg _) (hp (X η)) 2

/-- Projection preserves smoothness of the angular extension and contracts its energy. -/
theorem self_xy_one_project {X : 𝔽 → 𝔼} (hX : ContDiffOn ℝ ∞ (homExt X) {0}ᶜ)
    (P : 𝔼 →L[ℝ] 𝔽) (hp : ∀ ξ, ‖P ξ‖ ≤ ‖ξ‖) :
    let B := fun y => P (X y)
    ContDiffOn ℝ ∞ (homExt B) {0}ᶜ ∧
      (∫ η : 𝕋, ‖B η‖ ^ 2 ∂σ) ≤ (∫ η : 𝕋, ‖X η‖ ^ 2 ∂σ) ∧
      (∫ η : 𝕋, gradNormSq (homExt B) η ∂σ) ≤ ∫ η : 𝕋, gradNormSq (homExt X) η ∂σ := by
  intro B
  have hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ := contDiffOn_homExt_CLM_comp P hX
  refine ⟨hB, self_xy_one_project_norm (continuous_sphere_restrict hX.continuousOn) P hp, ?_⟩
  have iB := integrable_sphere_of_continuousOn 5 _
    (contDiffOn_gradNormSq hB isOpen_compl_singleton).continuousOn
  have iX := integrable_sphere_of_continuousOn 5 _
    (contDiffOn_gradNormSq hX isOpen_compl_singleton).continuousOn
  refine integral_mono iB iX fun η => ?_
  have hn : (η : 𝔽) ∈ ({0}ᶜ : Set 𝔽) := ne_zero_of_mem_unit_sphere η
  have hd := (hX.differentiableOn (by norm_num)).differentiableAt
    (isOpen_compl_singleton.mem_nhds hn)
  have he : homExt B = P ∘ homExt X := rfl
  unfold gradNormSq
  rw [he, fderiv_comp (η : 𝔽) P.differentiableAt hd, P.fderiv]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hp _) 2

end HarmonicMap
