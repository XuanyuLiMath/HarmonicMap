module

public import HarmonicMap.SixSphere.SelfLEPrice
import Mathlib.Tactic.Ring

/-!
# The two weighted columns after projection

III.6B.1 of `main.tex`. Subtract the projection in every
matrix entry before combining the two columns of the source.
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

private theorem le_sum {ν : Measure ℝ} {F P G H Q K : ℝ → ℝ}
    (h : Integrable F ν ∧ Integrable P ν ∧ Integrable G ν ∧
      (∫ t, G t ∂ν) = (∫ t, F t ∂ν) - ∫ t, P t ∂ν)
    (k : Integrable H ν ∧ Integrable Q ν ∧ Integrable K ν ∧
      (∫ t, K t ∂ν) = (∫ t, H t ∂ν) - ∫ t, Q t ∂ν) :
    Integrable (fun t => G t / 20 + K t / 280) ν ∧
      (∫ t, G t / 20 + K t / 280 ∂ν) =
        (∫ t, F t / 20 + H t / 280 ∂ν) - ∫ t, P t / 20 + Q t / 280 ∂ν := by
  obtain ⟨iF, iP, iG, hG⟩ := h
  obtain ⟨iH, iQ, iK, hK⟩ := k
  refine ⟨(iG.div_const _).add (iK.div_const _), ?_⟩
  rw [integral_add (iG.div_const _) (iK.div_const _),
    integral_add (iF.div_const _) (iH.div_const _), integral_add (iP.div_const _) (iQ.div_const _)]
  simp only [integral_div, hG, hK]
  ring

/-- The two column weights of (EV1), with their full projected credit. -/
theorem self_le_pair (a : 𝔼) (ha : ‖a‖ = 1) (w : ℝ)
    {h k : ℝ → ℝ} {S N T R : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hk : ContinuousOn k (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (ht : ContinuousOn T (Icc (-1) 1)) (hr : ContinuousOn R (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := selfLEProj ν h
    let K := selfLEProj ν k
    let A := selfLEMat ν S
    let B := selfLEMat ν N
    let D := selfLEMat ν T
    let E := selfLEMat ν R
    let F := fun t => selfLEPair w (h t) (k t) (S t) (N t) (T t) (R t)
    let P := fun t => selfLEPair w (H t) (K t) (A t) (B t) (D t) (E t)
    let G := fun t => selfLEPair w (h t - H t) (k t - K t) (S t - A t)
      (N t - B t) (T t - D t) (R t - E t)
    Integrable G ν ∧ (∫ t, G t ∂ν) = (∫ t, F t ∂ν) - ∫ t, P t ∂ν := by
  intro ν H K A B D E F P G
  exact le_sum (self_le_price_residual a ha w hh hs hn) (self_le_price_residual a ha w hk ht hr)

end HarmonicMap
