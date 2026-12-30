module

public import HarmonicMap.SixSphere.SelfLETest
public import HarmonicMap.SixSphere.SelfLEPair
public import HarmonicMap.SixSphere.SelfLEPoint
public import HarmonicMap.SixSphere.SelfLEShape

/-!
# The projected square on the high mean

III.6B.1 of `main.tex`. In (EV1), the three fields in each column
are arbitrary continuous coefficients satisfying the angular
constraints. The full cost still contains the radial derivatives.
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

/-- Equation (EV1) in terms of the two weighted columns and their low projections. -/
theorem self_le_one (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    (w C : ℝ) (hw : 1 < w) (hc : 0 < C)
    {Y : ℝ → 𝔽} {h k : ℝ → ℝ} {S N T R : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hk : ContinuousOn k (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (ht : ContinuousOn T (Icc (-1) 1)) (hr : ContinuousOn R (Icc (-1) 1))
    (he : ∀ t, (S t)ᵀ = S t ∧ (S t).trace = 0 ∧ (N t)ᵀ = -N t)
    (he' : ∀ t, (T t)ᵀ = T t ∧ (T t).trace = 0 ∧ (R t)ᵀ = -R t)
    (hy : ContinuousOn Y (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := selfLEProj ν h
    let K := selfLEProj ν k
    let A := selfLEMat ν S
    let B := selfLEMat ν N
    let D := selfLEMat ν T
    let E := selfLEMat ν R
    let F := fun t => selfLEPair w (h t) (k t) (S t) (N t) (T t) (R t)
    let P := fun t => selfLEPair w (H t) (K t) (A t) (B t) (D t) (E t)
    let X := fun t => selfLEAct (h t) (S t) (N t) b + selfLEAct (k t) (T t) (R t) v
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    (∀ p : 𝔽, (∫ t, ⟪p, Y t⟫ ∂ν) = 0 ∧ (∫ t, (t ^ 2 - 1 / 7) * ⟪p, Y t⟫ ∂ν) = 0) →
    -g / (4 * C) * ((∫ t, F t ∂ν) - (∫ t, P t ∂ν)) ≤
      C * (∫ t, ‖Y t‖ ^ 2 ∂ν) + ∫ t, ⟪X t, Y t⟫ ∂ν := by
  intro ν H K A B D E F P X g ho
  let p := fun t => selfLEAct (h t) (S t) (N t) b
  let q := fun t => selfLEAct (k t) (T t) (R t) v
  let r := fun t => selfLEAct (h t - H t) (S t - A t) (N t - B t) b
  let s := fun t => selfLEAct (k t - K t) (T t - D t) (R t - E t) v
  refine self_le_test a ha (p := p) (q := q) (r := r) (s := s) C (-g / (4 * C)) hy
    (self_le_pair a ha w hh hk hs hn ht hr) (self_le_high a ha b hh hs hn hy ho)
    (self_le_high a ha v hk ht hr hy ho) ?_
  intro t
  obtain ⟨-, -, -, h₁, h₂, h₃⟩ := self_le_shape a ha hs he t
  obtain ⟨-, -, -, h₄, h₅, h₆⟩ := self_le_shape a ha ht he' t
  exact self_le_point b v (Y t) w C (h t - H t) (k t - K t) hw hc _ _ _ _ h₁ h₂ h₃ h₄ h₅ h₆

end HarmonicMap
