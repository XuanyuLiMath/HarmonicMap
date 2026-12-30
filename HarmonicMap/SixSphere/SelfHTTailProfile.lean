module

public import HarmonicMap.SixSphere.SelfHTLinkProfile
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Weighted derivative of the high angular profile

III.5B.2 of `main.tex`. Remove the same four low angular projections
from the displacement and its weighted derivative along each meridian.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)

/-- The tail profiles are continuous up to the poles and differentiated on the open interval. -/
theorem self_ht_tail_profile {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (f : Fin 6 → 𝔼) :
    let F := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    let g := fun k t (η : 𝕋) => (⟪u (F t η), f k⟫ : ℝ) - (η : 𝔽) k
    let D := fun k t (η : 𝕋) => (⟪conformalField u a (F t η), f k⟫ : ℝ)
    let q := fun i t k => harmonicProj 5 i (g k t)
    let Z := fun i t k => harmonicProj 5 i (D k t)
    ∃ x X : ℝ → 𝓑, (∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, ⇑(x t k) =ᵐ[σ] g k t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, ⇑(X t k) =ᵐ[σ] D k t) ∧
      let y := x - q 0 - q 1 - q 2 - q 3
      let Y := X - Z 0 - Z 1 - Z 2 - Z 3
      ContinuousOn y (Icc (-1) 1) ∧ ContinuousOn Y (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t := by
  intro F g D q Z
  obtain ⟨x, X, cx, cX, dx, hx, hX⟩ := self_ht_link_profile hu B a h ha f
  have hp (i : ℕ) : ContinuousOn (q i) (Icc (-1) 1) ∧ ContinuousOn (Z i) (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (q i) ((1 - t ^ 2)⁻¹ • Z i t) t :=
    self_pair_link hu B a h ha f i
  refine ⟨x, X, hx, hX, ?_⟩
  intro y Y
  have cq (i) := (hp i).1
  have cZ (i) := (hp i).2.1
  refine ⟨(((cx.sub (cq 0)).sub (cq 1)).sub (cq 2)).sub (cq 3),
    (((cX.sub (cZ 0)).sub (cZ 1)).sub (cZ 2)).sub (cZ 3), fun t ht => ?_⟩
  have dq (i) := (hp i).2.2 t ht
  simp only [Y, Pi.sub_apply, smul_sub]
  exact ((((dx t ht).sub (dq 0)).sub (dq 1)).sub (dq 2)).sub (dq 3)

end HarmonicMap
