module

public import HarmonicMap.Defs.ConformalField
public import HarmonicMap.SixSphere.SelfPairLink
import Mathlib.Tactic.Choose
import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfJCMeridian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Smooth displacement and radial derivative as angular L² arrays

III.5B.2 of `main.tex`. Work in the same singular frame as (W7).
The weighted derivative extends continuously to the two poles.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "𝕂" => (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋))

local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)

/-- Simultaneous representatives before splitting into angular degrees. -/
theorem self_ht_link_profile {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (f : Fin 6 → 𝔼) :
    let F := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    let g := fun k t (η : 𝕋) => (⟪u (F t η), f k⟫ : ℝ) - (η : 𝔽) k
    let D := fun k t (η : 𝕋) => (⟪conformalField u a (F t η), f k⟫ : ℝ)
    ∃ x X : ℝ → 𝓑, ContinuousOn x (Icc (-1) 1) ∧ ContinuousOn X (Icc (-1) 1) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, ⇑(x t k) =ᵐ[σ] g k t) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, ⇑(X t k) =ᵐ[σ] D k t := by
  intro F g D
  obtain ⟨cU, cD, -⟩ := self_adjacent_continuous hu B a h ha
  have hp (k : Fin 6) : ∃ x X : ℝ → 𝓛,
      ContinuousOn x (Icc (-1) 1) ∧ ContinuousOn X (Icc (-1) 1) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ⇑(x t) =ᵐ[σ] g k t) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ⇑(X t) =ᵐ[σ] D k t := by
    have cη : ContinuousOn (fun q : ℝ × 𝕋 => (q.2 : 𝔽) k) 𝕂 :=
      ((EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).continuousOn
    refine self_ht_full_profile (f := g k) (D := D k) ?_ ?_ (fun t ht η => ?_)
    · exact (cU.inner (𝕜 := ℝ) (continuousOn_const (c := f k))).sub cη
    · exact cD.inner (𝕜 := ℝ) (continuousOn_const (c := f k))
    · exact ((self_jc_meridian hu B a h ha (f k) η).2.2 t ht).sub_const ((η : 𝔽) k)
  choose x X cx cX dx hx hX using hp
  exact ⟨fun t k => x k t, fun t k => X k t, continuousOn_pi.mpr cx, continuousOn_pi.mpr cX,
    fun t ht => hasDerivAt_pi.mpr fun k => dx k t ht, fun t ht k => hx k t ht,
    fun t ht k => hX k t ht⟩

end HarmonicMap
