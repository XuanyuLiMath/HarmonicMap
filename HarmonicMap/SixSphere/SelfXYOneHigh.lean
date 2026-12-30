module

public import HarmonicMap.SixSphere.SelfXYTwoScaled
import HarmonicMap.Link.Hessian
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two costs of the differentiated angular contribution

III.4C.1 of `main.tex`. The first moment uses the degree-two
lowering estimate, while the norm uses the full multiplier bound.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- Continuity and the two bounds for the angular term in the bracket. -/
theorem self_xy_one_high {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    (j : 𝔽) {D k : ℝ} (hk : 1 ≤ k) (hk' : k ≤ 1.1) (hd : 0 ≤ D) (hd' : D ≤ 6.8)
    (hu : 0 ≤ D / (3 * k)) (hu' : D / (3 * k) ≤ 2.27) :
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let F := ∫ η : 𝕋, B η ∂σ
    let T := fun η : 𝕋 => ∑ i, ⟪fderiv ℝ (homExt B) η (e i), e i⟫
    let Ψ := fun η : 𝕋 => D * (⟪(η : 𝔽), B η⟫ - ⟪(η : 𝔽), F⟫) - 3 * k * T η
    let C := fun η : 𝕋 => ⟪(η : 𝔽), j⟫ * Ψ η
    let E := ∫ η : 𝕋, gradNormSq (homExt B) η ∂σ
    Continuous C ∧ (∫ η, C η ^ 2 ∂σ) ≤ 3.3 ^ 2 * 1.5 * E * ‖j‖ ^ 2 ∧
      (∫ η, C η ∂σ) ^ 2 ≤ 5 * 19.8 ^ 2 / 12 / 36 * E * ‖j‖ ^ 2 := by
  intro e F T Ψ C E
  have he : 0 ≤ E := integral_nonneg fun _ => gradNormSq_nonneg _ _
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  obtain ⟨h₁, h₂⟩ := self_xy_two hB hk₀ hu hu' j
  refine ⟨?_, h₁.trans ?_, h₂.trans ?_⟩
  · have h' : Continuous fun η : 𝕋 => fderiv ℝ (homExt B) (η : 𝔽) := by
      refine (hB.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
        (by simp)).comp_continuous continuous_subtype_val ?_
      intro η
      exact fun h => one_ne_zero ((mem_sphere_zero_iff_norm.mp η.2).symm.trans
        (norm_eq_zero.mpr h))
    have hT : Continuous T := continuous_finsetSum _ fun i _ =>
      (h'.clm_apply continuous_const).inner continuous_const
    have h := continuous_sphere_restrict hB.continuousOn
    exact (continuous_subtype_val.inner continuous_const).mul ((continuous_const.mul
      ((continuous_subtype_val.inner h).sub (continuous_subtype_val.inner continuous_const))).sub
        (continuous_const.mul hT))
  · gcongr
    linarith only [hk']
  · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ he) (sq_nonneg _)
    have ht : |D - 18 * k| ≤ 19.8 := abs_le.mpr
      ⟨by linarith only [hk', hd], by linarith only [hd', hk]⟩
    have h := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at h
    linarith only [h]

end HarmonicMap
