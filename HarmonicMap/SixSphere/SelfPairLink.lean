module

public import HarmonicMap.Defs.ConformalField
public import HarmonicMap.SixSphere.SelfPairProjection
import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfJCMeridian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Angular projections of the link along meridians

III.2C.4, `main.tex` lines 11503–11515. The comparison vector depends
only on angle. Thus the weighted radial derivative of the projected
difference is the projection of the axial conformal field.
-/

open Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "𝕂" => (Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋))

/-- The degree-`i` angular coefficient and its weighted radial derivative extend
continuously to both poles, with the derivative formula on the open interval. -/
theorem self_pair_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (f : Fin 6 → 𝔼) (i : ℕ) :
    let F := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    let x := fun t k => harmonicProj 5 i (fun η : 𝕋 => (⟪u (F t η), f k⟫ : ℝ) - (η : 𝔽) k)
    let X := fun t k => harmonicProj 5 i (fun η : 𝕋 =>
      (⟪conformalField u a (F t η), f k⟫ : ℝ))
    ContinuousOn x (Icc (-1) 1) ∧ ContinuousOn X (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t := by
  intro F x X
  obtain ⟨cU, cD, -⟩ := self_adjacent_continuous hu B a h ha
  have hp (k : Fin 6) : ContinuousOn (fun t => x t k) (Icc (-1) 1) ∧
      ContinuousOn (fun t => X t k) (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (fun z => x z k) ((1 - t ^ 2)⁻¹ • X t k) t := by
    let g := fun t (η : 𝕋) => (⟪u (F t η), f k⟫ : ℝ) - (η : 𝔽) k
    let D := fun t (η : 𝕋) => (⟪conformalField u a (F t η), f k⟫ : ℝ)
    have cη : ContinuousOn (fun q : ℝ × 𝕋 => (q.2 : 𝔽) k) 𝕂 :=
      ((EuclideanSpace.proj k : 𝔽 →L[ℝ] ℝ).continuous.comp
        (continuous_subtype_val.comp continuous_snd)).continuousOn
    refine self_pair_projection i (f := g) (D := D) ?_ ?_ (fun t ht η => ?_)
    · exact (cU.inner (𝕜 := ℝ) (continuousOn_const (c := f k))).sub cη
    · exact cD.inner (𝕜 := ℝ) (continuousOn_const (c := f k))
    · exact ((self_jc_meridian hu B a h ha (f k) η).2.2 t ht).sub_const ((η : 𝔽) k)
  exact ⟨continuousOn_pi.mpr (fun k => (hp k).1), continuousOn_pi.mpr (fun k => (hp k).2.1),
    fun t ht => hasDerivAt_pi.mpr fun k => (hp k).2.2 t ht⟩

end HarmonicMap
