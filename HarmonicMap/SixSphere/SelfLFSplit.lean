module

public import HarmonicMap.SixSphere.SelfLFOne

/-!
# Separating the polynomial part of the mean

III.6A.4 and III.6B.1 of `main.tex`. The polynomial part of the source
will be used again in (6B.6). Its signed contribution remains
in the lower bound when (EV1) is applied.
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

/-- The integral of the full varying source splits at any continuous low profile. -/
theorem self_lf_mean (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {h h' : ℝ → ℝ} {S N S' N' : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hh' : ContinuousOn h' (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (hs' : ContinuousOn S' (Icc (-1) 1)) (hn' : ContinuousOn N' (Icc (-1) 1))
    (he : ∀ t, (S t)ᵀ = S t ∧ (S t).trace = 0 ∧ (N t)ᵀ = -N t)
    (he' : ∀ t, (S' t)ᵀ = S' t ∧ (S' t).trace = 0 ∧ (N' t)ᵀ = -N' t)
    {F P : ℝ → 𝔽} (hf : ContinuousOn F (Icc (-1) 1)) (hp : ContinuousOn P (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let J := fun t W => selfLFForm b v W t (h t) (S t) (N t) (h' t) (S' t) (N' t)
    (∫ t, J t (F t - P t) ∂ν) = (∫ t, J t (F t) ∂ν) - ∫ t, J t (P t) ∂ν := by
  intro ν J
  let Z := fun B V u t => selfLFColumn B V t (h t) (S t) (N t) (h' t) (S' t) (N' t) u
  have hc (B V : ℝ) (u : 𝔽) : ContinuousOn (Z B V u) (Icc (-1) 1) := by
    obtain ⟨h₁, h₂, h₃, -⟩ := self_lf_fields B V hh hh' hs hn hs' hn' he he'
    exact self_le_act_continuous u h₁ h₂ h₃
  have hJ (t : ℝ) (W : 𝔽) : J t W = ⟪Z 1 0 b t + Z 0 1 v t, W⟫ :=
    self_lf_columns b v W t (h t) (S t) (N t) (h' t) (S' t) (N' t)
      (he t).1 (he t).2.2 (he' t).1 (he' t).2.2
  have ci := (hc 1 0 b).add (hc 0 1 v)
  have iF : Integrable (fun t => ⟪Z 1 0 b t + Z 0 1 v t, F t⟫) ν :=
    self_pair_integrable a ha (ci.inner hf)
  have iP : Integrable (fun t => ⟪Z 1 0 b t + Z 0 1 v t, P t⟫) ν :=
    self_pair_integrable a ha (ci.inner hp)
  simp only [hJ, inner_sub_right]
  rw [integral_sub iF iP]

end HarmonicMap
