module

public import HarmonicMap.SixSphere.SelfCylInner
public import HarmonicMap.SixSphere.SelfCylUnique
public import HarmonicMap.SixSphere.SelfCylLinear
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith

/-!
# Mass of a cylindrical profile

III.2A.1 and III.4E.3 of `main.tex`. Angular mass has a
finite integral for the signed height law. Orthogonal projection
can only decrease that mass.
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

/-- Total angular mass is integrable and recovers the round norm. -/
theorem self_cyl_mass {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U : ℝ → 𝓗}
    (h : selfCylProfile e φ U) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    Integrable (fun t => ‖U t‖ ^ 2) ν ∧ (∫ t, ‖U t‖ ^ 2 ∂ν) = ‖φ‖ ^ 2 := by
  intro a ν
  have he : (∫ t, ‖U t‖ ^ 2 ∂ν) = ‖φ‖ ^ 2 := by
    simp_rw [← real_inner_self_eq_norm_sq]
    exact (self_cyl_profile_inner h h).symm
  refine ⟨?_, he⟩
  by_contra hn
  rw [integral_undef hn, eq_comm, sq_eq_zero_iff, norm_eq_zero] at he
  subst φ
  apply hn
  refine (integrable_zero ℝ ℝ ν).congr ?_
  filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
  simp [self_cyl_unique h (self_cyl_profile_zero e) t ht']

/-- A projected profile costs at most the full mass. -/
theorem self_cyl_contract {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛} {U V : ℝ → 𝓗}
    (h : selfCylProfile e φ U) (K : Submodule ℝ 𝓗) [K.HasOrthogonalProjection]
    (hv : ∀ t ∈ Icc (-1 : ℝ) 1, V t = K.starProjection (U t)) :
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, ‖V t‖ ^ 2 ∂ν) ≤ ‖φ‖ ^ 2 := by
  intro a ν
  obtain ⟨hi, he⟩ := self_cyl_mass h
  rw [← he]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi ?_
  filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with t ht
  have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
  rw [hv t ht']
  exact pow_le_pow_left₀ (norm_nonneg _) (K.norm_starProjection_apply_le _) _

end HarmonicMap
