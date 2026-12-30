module

public import HarmonicMap.SixSphere.SelfCylPreserve

/-!
# The angular part of a round harmonic

III.2A.1 and III.4E.3 of `main.tex`. An angular mode
and its complement are orthogonal round harmonics of the same
degree. Both have explicit smooth representatives on the sphere.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

variable {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ ψ : 𝓛} {U W : ℝ → 𝓗}

/-- Subtraction acts pointwise on every profile. -/
theorem self_cyl_profile_sub (h : selfCylProfile e φ U) (h' : selfCylProfile e ψ W) :
    selfCylProfile e (φ - ψ) (U - W) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    self_cyl_profile_add h (self_cyl_profile_smul (-1) h')

/-- The angular projection and its complement of one round harmonic. -/
theorem self_cyl_split (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (i : ℕ)
    {j : ℕ} (hφ : φ ∈ sphericalHarmonic 6 j) :
    let Q := (sphericalHarmonic 5 i).starProjection
    ∃ p ∈ sphericalHarmonic 6 j, ∃ U ∈ selfCylSpan j,
      selfCylProfile e φ U ∧ selfCylProfile e p (fun z => Q (U z)) ∧
      selfCylProfile e (φ - p) (fun z => U z - Q (U z)) ∧
      ⟪φ - p, p⟫ = 0 ∧ ‖φ‖ ^ 2 = ‖p‖ ^ 2 + ‖φ - p‖ ^ 2 ∧ (j < i → p = 0) := by
  intro Q
  obtain ⟨U, hu, h⟩ := self_cyl_restrict e hφ
  obtain ⟨p, hp, hr⟩ := self_cyl_preserve hφ h hu i
  have hg : selfCylProfile e (φ - p) (fun z => U z - Q (U z)) := self_cyl_profile_sub h hr
  have ho : ⟪φ - p, p⟫ = 0 := by
    rw [self_cyl_profile_inner hg hr]
    refine integral_eq_zero_of_ae ?_
    exact ae_of_all _ fun z =>
      Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
  refine ⟨p, hp, U, hu, h, hr, hg, ho, ?_, ?_⟩
  · have he := norm_add_sq_real (φ - p) p
    rw [sub_add_cancel, ho, mul_zero, add_zero] at he
    exact he.trans (add_comm _ _)
  · intro hj
    have hz := (self_cyl_project i hu).2 hj
    rw [hz] at hr
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [self_cyl_profile_inner hr hr]
    simp

end HarmonicMap
