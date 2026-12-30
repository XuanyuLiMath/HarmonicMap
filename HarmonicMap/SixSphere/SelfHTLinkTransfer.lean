module

public import HarmonicMap.SixSphere.SelfHTTailProfile
public import HarmonicMap.SixSphere.SelfHTTransfer
import Mathlib.Tactic.FunProp

/-!
# Transfer of the radial derivative on the smooth link

III.5B.2 of `main.tex`. Apply the identity for the skew interaction
to the original angular remainder in the frame of (2B.2).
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

local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Both high-mode radial expressions are integrable and have the same integral. -/
theorem self_ht_link_transfer {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (f : Fin 6 → 𝔼) (b v : 𝔽) :
    let F := fun (t : ℝ) (η : 𝕋) => B (Real.sqrt (1 - t ^ 2) • (η : 𝔽)) + t • a
    let g := fun k t (η : 𝕋) => (⟪u (F t η), f k⟫ : ℝ) - (η : 𝔽) k
    let D := fun k t (η : 𝕋) => (⟪conformalField u a (F t η), f k⟫ : ℝ)
    let q := fun i t k => harmonicProj 5 i (g k t)
    let Z := fun i t k => harmonicProj 5 i (D k t)
    ∃ x X : ℝ → 𝓑, (∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, ⇑(x t k) =ᵐ[σ] g k t) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, ⇑(X t k) =ᵐ[σ] D k t) ∧
      let y := x - q 0 - q 1 - q 2 - q 3
      let Y := X - Z 0 - Z 1 - Z 2 - Z 3
      let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
      let M := fun t : ℝ => (63.75 * (1 + 0.10 * t ^ 2) * Real.sqrt (1 - t ^ 2)) • j
      let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
      let d := selfPairDOne b v
      let D₁ := selfPairD b v
      let P := selfPairP b v
      let U := fun t => selfPairI (M t + P t - (8 : ℝ) • d t) (y t) (y t) -
        2 * t * selfPairI (D₁ t) (Y t) (y t)
      let G := fun t => selfPairI (M t - (5 : ℝ) • d t) (y t) (y t) -
        t * selfModeInteraction 0 (-(D₁ t)) (D₁ t) (y t) (Y t)
      Integrable U ν ∧ Integrable G ν ∧ (∫ t, G t ∂ν) = ∫ t, U t ∂ν := by
  intro F g D q Z
  obtain ⟨x, X, hx, hX, cy, cY, dy⟩ := self_ht_tail_profile hu B a h ha f
  refine ⟨x, X, hx, hX, ?_⟩
  intro y Y j M ν d D₁ P U G
  have hM : ContinuousOn M (Icc (-1) 1) := by unfold M; fun_prop
  exact self_ht_transfer a ha b v hM cy cY dy

end HarmonicMap
