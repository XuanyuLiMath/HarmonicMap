module

public import HarmonicMap.SixSphere.SelfNYLow
public import HarmonicMap.SixSphere.SelfNYHigh
public import HarmonicMap.SixSphere.SelfNYAdjust
public import HarmonicMap.SixSphere.SelfNYTrace
public import HarmonicMap.SixSphere.SelfNYK
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The complete signed trace estimate

III.7D.1 of `main.tex`. Insert the cubic trace bounds of
(FI3) into (FI21). Keep the signed inner product for the joint
bound on the two inverse squares in III.8.3.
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

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- The trace cost and the signed bounds on both low coefficients in (FI21). -/
theorem self_ny_signed (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) {Z t h u : ℝ} (hz : 0 < Z) (hz' : Z ≤ 28)
    (ht : 0.05 ≤ t) (ht' : t ≤ 2.71) (hu : u ∈ Icc 0 (5 * t)) (hh : h ∈ Icc 0 0.0203)
    {p X V Y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hy : |Y| ≤ X * V) (hg : 20 * X ^ 2 + 280 * V ^ 2 ≤ t)
    {r m c : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ 0.059)
    (hc : r * (0.100 - 2.56 * m) ≤ c) (hc' : c ≤ r * (0.102 - 1.67 * m)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let g := 20 * X ^ 2 + 280 * V ^ 2
    let H := fun z => F z - 2 * u * h
    let B := selfNYHFive (selfNLProj ν H).2.1 t h u
    let k := selfNYK 0.87 Z t
    let J := selfNYHThree (selfNLProj ν H).1 t h u c + k * B
    let A := (31.1 - 2.3 * k + (5.5 + 1.1 * k) * p) / 20
    let d := 62.5 + 12.5 * k
    let e := 4.4 + 2.8 * k + (15.2 + 3.3 * k) * p
    let U := A * g + t * (0.102 - 1.59 * m + 1.117 * k) + 0.0051 * u
    selfNOTrace ν H p X V Y →
    B ∈ Icc 0 (1.120 * t + 0.11 * g) ∧
    J ∈ Icc (-0.27 * g) (U - (280 * A - 26) * V ^ 2 - d * Y + e * X * V) ∧
    -selfMPResult ν 0.87 Z t (1 - h) c F ≤ selfNYTraceCost Z t g J B := by
  intro ν g H B k J A d e U hF
  have ht₀ : 0 ≤ t := by linarith only [ht]
  obtain ⟨hb, he⟩ := self_ny_trace a ha hf hz ht₀ hu.1 hu.2 hh.1 hh.2 hg c hF
  refine ⟨hb, ?_, he⟩
  have hk : 0.33 ≤ k ∧ k ≤ 0.71 :=
    (self_ny_interval (η := 0.87) le_rfl hz hz' ht ht').2
  have hl := self_ny_low hp hp' hx hv hy hk.1 hk.2 hF.1 hF.2.1
  have hn := self_ny_high hp hp' hx hv hy hk.1 hk.2 hF.1 hF.2.1
  have hs := self_ny_adjust hr hr' hm hm' hc hc' ht₀ hu.1 hh.1 hh.2 hk.1 hk.2
  dsimp only [J, selfNYHThree, B, selfNYHFive, U, A, d, e, g]
  constructor
  · linarith only [hl, hs.1, self_ny_floor X V t hg]
  · linarith only [hn, hs.2]

end HarmonicMap
