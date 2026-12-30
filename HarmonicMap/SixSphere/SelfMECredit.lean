module

public import HarmonicMap.SixSphere.SelfMEForm
public import HarmonicMap.SixSphere.SelfMEOne
public import HarmonicMap.SixSphere.SelfLFFields

/-!
# The projected credit for the linear source

III.6B.4 of `main.tex`. Each fraction removed from the signed
pairing is paid for by its own row of the projection.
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
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The cost of removing the three fractions from the low pairing in (6B.6). -/
theorem self_me_credit (a : 𝔼) (ha : ‖a‖ = 1) (b v p q : 𝔽)
    (w C x y z : ℝ) (hw : 1 < w) (hc : 0 < C)
    {h h' : ℝ → ℝ} {S N S' N' : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hh' : ContinuousOn h' (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (hs' : ContinuousOn S' (Icc (-1) 1)) (hn' : ContinuousOn N' (Icc (-1) 1))
    (he : ∀ t, (S t)ᵀ = S t ∧ (S t).trace = 0 ∧ (N t)ᵀ = -N t)
    (he' : ∀ t, (S' t)ᵀ = S' t ∧ (S' t).trace = 0 ∧ (N' t)ᵀ = -N' t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := fun B V t => selfLFTrace B V t (h t) (h' t)
    let T := fun B V t => selfLFSym B V t (S t) (S' t)
    let R := fun B V t => selfLFSkew B V t (N t) (N' t)
    let P := fun B V => selfLEProj ν (H B V)
    let A := fun B V => selfLEMat ν (T B V)
    let D := fun B V => selfLEMat ν (R B V)
    let K := fun t => selfLEPair w (P 1 0 t) (P 0 1 t) (A 1 0 t) (D 1 0 t) (A 0 1 t) (D 0 1 t)
    let F := fun t : ℝ => p + (t ^ 2 - 1 / 7) • q
    let Z := fun t => selfMEForm b v (F t) t x y z (h t) (S t) (N t) (h' t) (S' t) (N' t)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    Integrable Z ν ∧
      -g / (4 * C) * (∫ t, K t ∂ν) ≤
        selfMEFactor w C x y z * (∫ t, ‖F t‖ ^ 2 ∂ν) + ∫ t, Z t ∂ν := by
  intro ν H T R P A D K F Z g
  obtain ⟨h₁, h₂, h₃, h₄⟩ := self_lf_fields 1 0 hh hh' hs hn hs' hn' he he'
  obtain ⟨k₁, k₂, k₃, k₄⟩ := self_lf_fields 0 1 hh hh' hs hn hs' hn' he he'
  have hZ : Z = fun t =>
      selfMEPair b v (F t) x y z (H 1 0 t) (H 0 1 t)
        (T 1 0 t) (R 1 0 t) (T 0 1 t) (R 0 1 t) :=
    funext fun t => self_me_form b v (F t) t x y z (h t) (S t) (N t) (h' t) (S' t) (N' t)
      (he t).1 (he t).2.2 (he' t).1 (he' t).2.2
  rw [hZ]
  exact self_me_one a ha b v p q w C x y z hw hc h₁ k₁ h₂ h₃ k₂ k₃ h₄ k₄

end HarmonicMap
