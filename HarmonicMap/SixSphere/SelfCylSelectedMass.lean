module

public import HarmonicMap.SixSphere.SelfCylBessel
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith

/-!
# Mass Parseval in one angular degree

III.2A.1 and III.4E.3 of `main.tex`. The two mass
bounds for complementary projections add up to an identity.
This recovers equality in each bound separately.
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

private theorem cyl_mass_complement {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛}
    {U : ℝ → 𝓗} (h : selfCylProfile e φ U) (K : Submodule ℝ 𝓗) [K.HasOrthogonalProjection]
    (hv : ContinuousOn (fun t => K.starProjection (U t)) (Icc (-1) 1)) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, ‖Kᗮ.starProjection (U t)‖ ^ 2 ∂ν) =
      ‖φ‖ ^ 2 - ∫ t, ‖K.starProjection (U t)‖ ^ 2 ∂ν := by
  intro a ν
  have hi : Integrable (fun t => ‖K.starProjection (U t)‖ ^ 2) ν :=
    self_pair_integrable a (e.norm_eq_one _) (hv.norm.pow 2)
  obtain ⟨hm, he⟩ := self_cyl_mass h
  rw [← he, ← integral_sub hm hi]
  refine integral_congr_ae ?_
  filter_upwards with t
  rw [K.norm_sq_eq_add_norm_sq_starProjection (U t), add_sub_cancel_left]

/-- Each latitude mode has exactly the mass of its round components. -/
theorem self_cyl_selected_mass {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) (i : ℕ) {p : ℕ → 𝓛} {W : ℕ → ℝ → 𝓗}
    (hp : ∀ j, p j ∈ sphericalHarmonic 6 j)
    (hw : ∀ j, selfCylProfile e (p j) (fun t => (sphericalHarmonic 5 i).starProjection (W j t)))
    (hg : ∀ j, selfCylProfile e ((sphericalHarmonic 6 j).starProjection φ - p j)
      (fun t => W j t - (sphericalHarmonic 5 i).starProjection (W j t)))
    (ho : ∀ j, ⟪(sphericalHarmonic 6 j).starProjection φ - p j, p j⟫ = 0)
    (hn : ∀ j, ‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2 =
      ‖p j‖ ^ 2 + ‖(sphericalHarmonic 6 j).starProjection φ - p j‖ ^ 2)
    (hv : ContinuousOn (fun t => (sphericalHarmonic 5 i).starProjection (U t)) (Icc (-1) 1)) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    HasSum (fun j => ‖p j‖ ^ 2)
      (∫ t, ‖(sphericalHarmonic 5 i).starProjection (U t)‖ ^ 2 ∂ν) := by
  intro a ν
  let K := sphericalHarmonic 5 i
  let P := fun j => (sphericalHarmonic 6 j).starProjection φ
  let g := fun j => P j - p j
  have hm (j : ℕ) : g j ∈ sphericalHarmonic 6 j :=
    Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) (hp j)
  have ht (j : ℕ) : ⟪g j, (sphericalHarmonic 6 j).starProjection φ - g j⟫ = 0 := by
    change ⟪P j - p j, P j - (P j - p j)⟫ = 0
    rw [sub_sub_cancel]
    exact ho j
  have hz (j : ℕ) (t : ℝ) : K.starProjection (W j t - K.starProjection (W j t)) = 0 := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem _ _), sub_self]
  have he (j : ℕ) : ‖(sphericalHarmonic 6 j).starProjection φ‖ ^ 2 - ‖g j‖ ^ 2 = ‖p j‖ ^ 2 :=
    sub_eq_of_eq_add (hn j)
  have h₁ := self_cyl_bessel h K hm hg ht hz
  simp only [he] at h₁
  have h₂ := (self_cyl_bessel h Kᗮ hp hw
    (fun j => inner_eq_zero_symm.mp (ho j))
    (fun j t => Submodule.starProjection_orthogonal_apply_eq_zero
      (Submodule.starProjection_apply_mem _ _))).2
  have h₃ := (self_cyl_parseval φ).sub h₁.1.hasSum
  rw [cyl_mass_complement h K hv, h₃.tsum_eq] at h₂
  have heq := h₁.2.antisymm (by linarith only [h₂])
  rw [heq]
  exact h₁.1.hasSum

end HarmonicMap
