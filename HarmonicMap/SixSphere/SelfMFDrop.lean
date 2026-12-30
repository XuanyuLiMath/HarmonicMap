module

public import HarmonicMap.SixSphere.SelfMEDrop
public import HarmonicMap.SixSphere.SelfMFNorm

/-!
# Removal cost for the polynomial angular mean

III.6B.4 of `main.tex`. Insert the actual low modes
and evaluate the norm in (6B.6).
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

/-- The charge written using just the two amplitudes in the polynomial. -/
theorem self_mf_drop (a : 𝔼) (ha : ‖a‖ = 1) (b v m : 𝔽)
    (w C x y z L : ℝ) (hw : 1 < w) (hc : 0 < C)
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
    let F := fun t : ℝ => m + (21 / 8 * (t ^ 2 - 1 / 7)) • b
    let Q := fun t => selfLFForm b v (F t) t (h t) (S t) (N t) (h' t) (S' t) (N' t)
    let Z := fun t => selfMEForm b v (F t) t (1 - x) (1 - y) (1 - z)
      (h t) (S t) (N t) (h' t) (S' t) (N' t)
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    (-g) / (4 * C) * L + (∫ t, Z t ∂ν) - selfMEFactor w C x y z *
      (‖m‖ ^ 2 + 3 / 16 * ‖b‖ ^ 2) ≤
      (-g) / (4 * C) * (L - ∫ t, K t ∂ν) + ∫ t, Q t ∂ν := by
  intro ν H T R P A D K F Q Z g
  have hf : F = fun t : ℝ => m + (t ^ 2 - 1 / 7) • ((21 / 8 : ℝ) • b) := by
    funext t
    unfold F
    rw [smul_smul, mul_comm _ (21 / 8 : ℝ)]
  have hnorm : (∫ t, ‖F t‖ ^ 2 ∂ν) = ‖m‖ ^ 2 + 3 / 16 * ‖b‖ ^ 2 := self_mf_norm a ha m b
  rw [← hnorm]
  unfold Q Z
  rw [hf]
  exact self_me_drop a ha b v m ((21 / 8 : ℝ) • b) w C x y z L hw hc
    hh hh' hs hn hs' hn' he he'

end HarmonicMap
