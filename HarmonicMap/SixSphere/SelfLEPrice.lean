module

public import HarmonicMap.SixSphere.SelfLEMat
import Mathlib.Tactic.Ring

/-!
# The weighted projection term in one column

III.6B.1 of `main.tex`. Distribute the projection identity over
the trace, symmetric and skew rows with the three weights of (EV1).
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

/-- The integrated price of a single column in terms of the three squared norms. -/
theorem self_le_price (a : 𝔼) (ha : ‖a‖ = 1) (w : ℝ) {h : ℝ → ℝ} {S N : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let u := w / (w - 1)
    let v := 5 * u / (5 * u - 3)
    let F := fun t => selfLEPrice w (h t) (S t) (N t)
    Integrable F ν ∧
      (∫ t, F t ∂ν) = w * (∫ t, h t ^ 2 ∂ν) + u * (∫ t, ‖S t‖ ^ 2 ∂ν) +
        v * (∫ t, ‖N t‖ ^ 2 ∂ν) := by
  intro ν u v F
  have i₁ : Integrable (fun t => w * h t ^ 2) ν :=
    (self_pair_integrable a ha (hh.pow 2)).const_mul w
  have i₂ : Integrable (fun t => u * ‖S t‖ ^ 2) ν :=
    (self_pair_integrable a ha (hs.norm.pow 2)).const_mul u
  have i₃ : Integrable (fun t => v * ‖N t‖ ^ 2) ν :=
    (self_pair_integrable a ha (hn.norm.pow 2)).const_mul v
  refine ⟨(i₁.add i₂).add i₃, ?_⟩
  change (∫ t, w * h t ^ 2 + u * ‖S t‖ ^ 2 + v * ‖N t‖ ^ 2 ∂ν) = _
  rw [integral_add (i₁.fun_add i₂) i₃, integral_add i₁ i₂, integral_const_mul,
    integral_const_mul, integral_const_mul]

/-- Subtract the low projected price before completing the square on the high mean. -/
theorem self_le_price_residual (a : 𝔼) (ha : ‖a‖ = 1) (w : ℝ) {h : ℝ → ℝ} {S N : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let k := selfLEProj ν h
    let T := selfLEMat ν S
    let R := selfLEMat ν N
    let F := fun t => selfLEPrice w (h t) (S t) (N t)
    let P := fun t => selfLEPrice w (k t) (T t) (R t)
    let G := fun t => selfLEPrice w (h t - k t) (S t - T t) (N t - R t)
    Integrable F ν ∧ Integrable P ν ∧ Integrable G ν ∧
      (∫ t, G t ∂ν) = (∫ t, F t ∂ν) - ∫ t, P t ∂ν := by
  intro ν k T R F P G
  have hk : ContinuousOn k (Icc (-1) 1) := (self_le_proj_continuous ν h).continuousOn
  have ht : ContinuousOn T (Icc (-1) 1) := (self_le_mat_continuous ν S).continuousOn
  have hr : ContinuousOn R (Icc (-1) 1) := (self_le_mat_continuous ν N).continuousOn
  obtain ⟨iF, hF⟩ := self_le_price a ha w hh hs hn
  obtain ⟨iP, hP⟩ := self_le_price a ha w hk ht hr
  obtain ⟨iG, hG⟩ := self_le_price a ha w (h := fun t => h t - k t)
    (S := fun t => S t - T t) (N := fun t => N t - R t) (hh.sub hk) (hs.sub ht) (hn.sub hr)
  refine ⟨iF, iP, iG, ?_⟩
  rw [hG, hF, hP, (self_le_residual a ha hh).2.2, self_le_mat a ha hs, self_le_mat a ha hn]
  unfold k T R ν
  ring

end HarmonicMap
