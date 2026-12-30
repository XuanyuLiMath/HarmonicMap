module

public import HarmonicMap.SixSphere.SelfLEOne
public import HarmonicMap.SixSphere.SelfLFFields
public import HarmonicMap.SixSphere.SelfLFColumns

/-!
# The projected bound for the source on the high mean

III.6A.4 and III.6B.1 of `main.tex`. The angular frame enters through
its trace, symmetric and skew fields and the three corresponding
weighted derivatives. Both projection terms use the same measure.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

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

/-- Equation (EV1) with the actual radial coefficients and the complete projection credit. -/
theorem self_lf_one (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    (w C : ℝ) (hw : 1 < w) (hc : 0 < C) {Y : ℝ → 𝔽}
    {h h' : ℝ → ℝ} {S N S' N' : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hh' : ContinuousOn h' (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (hs' : ContinuousOn S' (Icc (-1) 1)) (hn' : ContinuousOn N' (Icc (-1) 1))
    (he : ∀ t, (S t)ᵀ = S t ∧ (S t).trace = 0 ∧ (N t)ᵀ = -N t)
    (he' : ∀ t, (S' t)ᵀ = S' t ∧ (S' t).trace = 0 ∧ (N' t)ᵀ = -N' t)
    (hy : ContinuousOn Y (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := fun B V t => selfLFTrace B V t (h t) (h' t)
    let T := fun B V t => selfLFSym B V t (S t) (S' t)
    let R := fun B V t => selfLFSkew B V t (N t) (N' t)
    let P := fun B V => selfLEProj ν (H B V)
    let A := fun B V => selfLEMat ν (T B V)
    let D := fun B V => selfLEMat ν (R B V)
    let L := fun t => selfLEPair w (H 1 0 t) (H 0 1 t) (T 1 0 t) (R 1 0 t) (T 0 1 t) (R 0 1 t)
    let K := fun t => selfLEPair w (P 1 0 t) (P 0 1 t) (A 1 0 t) (D 1 0 t) (A 0 1 t) (D 0 1 t)
    let Z := fun t => selfLFForm b v (Y t) t (h t) (S t) (N t) (h' t) (S' t) (N' t)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    (∀ p : 𝔽, (∫ t, ⟪p, Y t⟫ ∂ν) = 0 ∧ (∫ t, (t ^ 2 - 1 / 7) * ⟪p, Y t⟫ ∂ν) = 0) →
    -g / (4 * C) * ((∫ t, L t ∂ν) - (∫ t, K t ∂ν)) ≤
      C * (∫ t, ‖Y t‖ ^ 2 ∂ν) + ∫ t, Z t ∂ν := by
  intro ν H T R P A D L K Z g ho
  obtain ⟨h₁, h₂, h₃, h₄⟩ := self_lf_fields 1 0 hh hh' hs hn hs' hn' he he'
  obtain ⟨k₁, k₂, k₃, k₄⟩ := self_lf_fields 0 1 hh hh' hs hn hs' hn' he he'
  have hZ : Z = fun t =>
      ⟪selfLFColumn 1 0 t (h t) (S t) (N t) (h' t) (S' t) (N' t) b +
        selfLFColumn 0 1 t (h t) (S t) (N t) (h' t) (S' t) (N' t) v, Y t⟫ :=
    funext fun t => self_lf_columns b v (Y t) t (h t) (S t) (N t) (h' t) (S' t) (N' t)
      (he t).1 (he t).2.2 (he' t).1 (he' t).2.2
  rw [hZ]
  exact self_le_one a ha b v w C hw hc h₁ k₁ h₂ h₃ k₂ k₃ h₄ k₄ hy ho

end HarmonicMap
