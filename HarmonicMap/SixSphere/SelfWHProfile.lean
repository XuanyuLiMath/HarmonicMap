module

public import HarmonicMap.SixSphere.SelfZonalOrtho
public import HarmonicMap.Sphere.DirStep
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Lifting the signed height modes to the round sphere

III.4A.1 and III.4A.4, `main.tex` lines 13618–13700 and 13839–13933.
Pull the recurrence and the normalization back from the height law.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- Normalized lifts with their multiplication recurrence and constant mode. -/
theorem self_wh_profile (a : 𝔼) (ha : ‖a‖ = 1) :
    ∃ P : ℕ → 𝓛, (∀ j, ⇑(P j) =ᵐ[μ] fun ξ => selfZonal j ⟪(ξ : 𝔼), a⟫) ∧
      (∀ j, ‖P j‖ ^ 2 = 1) ∧ sphericalHarmonic 6 0 = Submodule.span ℝ {P 0} ∧
      ∀ j, sphereMul 6 a (P j) = selfZonalC j • P (j + 1) +
        selfZonalLower j • P (j - 1) := by
  let z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
  have hz : Continuous z := continuous_subtype_val.inner continuous_const
  have hm (j : ℕ) : MemLp (fun ξ => selfZonal j (z ξ)) 2 μ :=
    ((self_zonal_continuous j).comp hz).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let P := fun j => (hm j).toLp _
  have hae (j : ℕ) : ⇑(P j) =ᵐ[μ] fun ξ => selfZonal j (z ξ) := (hm j).coeFn_toLp
  refine ⟨P, hae, ?_, ?_, ?_⟩
  · intro j
    have h : (∫ t, selfZonal j t * selfZonal j t ∂((μ).map z)) = 1 := by
      exact (self_zonal_ortho a ha j j).trans (ite_eq_left rfl)
    have hc : Continuous (fun t => selfZonal j t * selfZonal j t) :=
      (self_zonal_continuous j).mul (self_zonal_continuous j)
    rw [integral_map hz.measurable.aemeasurable hc.aestronglyMeasurable] at h
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ (hae j) (hae j)]
    exact h
  · have h : P 0 = (memLp_const (1 : ℝ)).toLp (fun _ : 𝕊 => (1 : ℝ)) := by
      apply Lp.ext
      refine (hae 0).trans (Filter.EventuallyEq.trans ?_ (MemLp.coeFn_toLp _).symm)
      exact Filter.Eventually.of_forall fun ξ => by
        change selfZonal 0 (z ξ) = 1
        rw [selfZonal]
    rw [h, sphericalHarmonic_zero_eq]
  · intro j
    apply Lp.ext
    filter_upwards [coeFn_sphereMul 6 a (P j), hae j, hae (j + 1), hae (j - 1),
      Lp.coeFn_add (selfZonalC j • P (j + 1)) (selfZonalLower j • P (j - 1)),
      Lp.coeFn_smul (selfZonalC j) (P (j + 1)), Lp.coeFn_smul (selfZonalLower j) (P (j - 1))]
      with ξ h h₁ h₂ h₃ h₄ h₅ h₆
    rw [h, h₁, h₄, Pi.add_apply, h₅, h₆, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, h₂, h₃]
    exact self_zonal_step j (z ξ)

end HarmonicMap
