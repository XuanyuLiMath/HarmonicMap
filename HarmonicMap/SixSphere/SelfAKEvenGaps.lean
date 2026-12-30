module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfAKCenterDerivative
public import HarmonicMap.SixSphere.SelfAKGap

/-!
# The three gaps in the even estimate

III.5A.3 of `main.tex`. All three deviations satisfy the same weighted gap.
Keep them separate for the later uses of the derivative terms.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Nonnegativity of each E in (AK2) for the first moment and its weighted derivative. -/
theorem self_ak_even_gaps (a : 𝔼) (ha : ‖a‖ = 1) (v : 𝕄) (h₀ : ℝ)
    {M D : ℝ → 𝕄} (cM : ContinuousOn M (Icc (-1) 1)) (cD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt M ((1 - t ^ 2)⁻¹ • D t) t) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    let B := fun t => 6.3536 + 1.14 * s t
    let L := fun t => 50.2 + 13.5 * s t
    let O := fun t => (1 / 2 : ℝ) • (M t + M (-t))
    let E := fun t => (1 / 2 : ℝ) • (D t - D (-t))
    let R := fun t => selfAKSym (O t) - v
    let N := fun t => selfAKSkew (O t)
    let H := fun t => selfAKTrace (O t) - h₀
    let DR := fun t => selfAKSym (E t)
    let DN := fun t => selfAKSkew (E t)
    let DH := fun t => selfAKTrace (E t)
    (∀ i j, (∫ t, r t * R t i j ∂ρ) = 0) →
    (∀ i j, (∫ t, r t * N t i j ∂ρ) = 0) →
    (∫ t, r t * H t ∂ρ) = 0 →
    (∫ t, L t * ‖R t‖ ^ 2 ∂ρ) ≤ (∫ t, B t * ‖DR t‖ ^ 2 ∂ρ) ∧
    (∫ t, L t * ‖N t‖ ^ 2 ∂ρ) ≤ (∫ t, B t * ‖DN t‖ ^ 2 ∂ρ) ∧
    (∫ t, L t * H t ^ 2 ∂ρ) ≤ (∫ t, B t * DH t ^ 2 ∂ρ) := by
  intro ρ s r B L O E R N H DR DN DH hR hN hH
  obtain ⟨cO, cE, he, hO⟩ := self_ak_even_meridian cM cD hd
  obtain ⟨A, J, C, hA, hJ, hC⟩ := self_ak_frame_maps
  refine ⟨?_, ?_, ?_⟩
  · have h := self_ak_center_derivative A v cO cE he hO
    unfold R at hR
    unfold R DR
    rw [← hA] at hR ⊢
    exact self_ak_gap_matrix a ha h.1 h.2.1 h.2.2.1 h.2.2.2 hR
  · have h := self_ak_center_derivative J 0 cO cE he hO
    simp only [sub_zero] at h
    unfold N at hN
    unfold N DN
    rw [← hJ] at hN ⊢
    exact self_ak_gap_matrix a ha h.1 h.2.1 h.2.2.1 h.2.2.2 hN
  · have h := self_ak_center_derivative C h₀ cO cE he hO
    simp only [hC] at h
    exact self_ak_gap_trace a ha h.1 h.2.1 h.2.2.1 h.2.2.2 hH

end HarmonicMap
