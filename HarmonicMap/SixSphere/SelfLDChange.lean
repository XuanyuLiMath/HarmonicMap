module

public import HarmonicMap.SixSphere.SelfPairHTTwo

/-!
# Changing the differentiated profile in both pairings

III.6A.5 of `main.tex`. Transfer the derivative in two opposite
directions at the same time, retaining the subtraction sign.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ld_change {ν : Measure ℝ} {L R A B F G : ℝ → ℝ}
    (iL : Integrable L ν) (iR : Integrable R ν) (iA : Integrable A ν) (iB : Integrable B ν)
    (e : (∫ t, L t ∂ν) = ∫ t, R t ∂ν) (f : (∫ t, A t ∂ν) = ∫ t, B t ∂ν)
    (h : ∀ᵐ t ∂ν, L t - B t = F t ∧ R t - A t = G t) :
    Integrable F ν ∧ Integrable G ν ∧ (∫ t, F t ∂ν) = ∫ t, G t ∂ν := by
  have h₁ : (fun t => L t - B t) =ᵐ[ν] F := h.mono fun _ ht => ht.1
  have h₂ : (fun t => R t - A t) =ᵐ[ν] G := h.mono fun _ ht => ht.2
  refine ⟨(iL.sub iB).congr h₁, (iR.sub iA).congr h₂, ?_⟩
  rw [← integral_congr_ae h₁, ← integral_congr_ae h₂, integral_sub iL iB, integral_sub iR iA, e, f]

/-- The two adjoint placements of the derivative in (6A.3) have equal integrals. -/
theorem self_ld_change (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {J M : ℝ → 𝔽} {x y X Y C E : ℝ → 𝓑} {F G : ℝ → ℝ}
    (hJ : ContinuousOn J (Icc (-1) 1)) (hM : ContinuousOn M (Icc (-1) 1))
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (hX : ContinuousOn X (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t)
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t)
    (hC : ContinuousOn C (Icc (-1) 1)) (hE : ContinuousOn E (Icc (-1) 1))
    (hdC : ∀ t ∈ Ioo (-1) 1, HasDerivAt C ((1 - t ^ 2)⁻¹ • E t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let d := selfPairDOne b v
    let D := selfPairD b v
    let P := selfPairP b v
    (∀ᵐ t ∂ν,
      selfPairLeft 1 t 0 (J t) (M t) (d t) (D t) (P t) (x t) (y t) (X t) -
        selfPairRight 2 t 0 (J t) (M t) (d t) (D t) (P t) (y t) (C t) (E t) = F t ∧
      selfPairRight 1 t 0 (J t) (M t) (d t) (D t) (P t) (x t) (y t) (Y t) -
        selfPairLeft 2 t 0 (J t) (M t) (d t) (D t) (P t) (y t) (C t) (Y t) = G t) →
    Integrable F ν ∧ Integrable G ν ∧ (∫ t, F t ∂ν) = ∫ t, G t ∂ν := by
  intro ν d D P h
  obtain ⟨-, iL, iR, -, hL, hR, -⟩ := self_pair_ht_two a ha 1 0 b v hJ hM hx hy hX hY hdx hdy
  obtain ⟨-, iA, iB, -, hA, hB, -⟩ := self_pair_ht_two a ha 2 0 b v hJ hM hy hC hY hE hdy hdC
  exact ld_change iL iR iA iB (hL.trans hR.symm) (hA.trans hB.symm) h

end HarmonicMap
