module

public import HarmonicMap.SixSphere.SelfNGRow
public import HarmonicMap.SixSphere.SelfNGColumns
public import HarmonicMap.SixSphere.SelfNAFull
public import HarmonicMap.SixSphere.SelfMZData
public import HarmonicMap.SixSphere.SelfNFYB
public import HarmonicMap.SixSphere.SelfNFYV
public import HarmonicMap.SixSphere.SelfNFDB
public import HarmonicMap.SixSphere.SelfNFDV
public import HarmonicMap.SixSphere.SelfNFAB
public import HarmonicMap.SixSphere.SelfNFAV
public import HarmonicMap.SixSphere.SelfNFNB
public import HarmonicMap.SixSphere.SelfNFNV
import Mathlib.Tactic.Linarith

/-!
# The signed minimizer with the full parameter

III.7B.4 of `main.tex`. Use the same four pairs of signed triples
for the polynomial and for its weighted derivative.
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

/-- The eight rows (FI13) for the actual minimizing quadratic in (FL2). -/
theorem self_ng_signed (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) {h : ℝ}
    (hh : 0 ≤ h) (hh' : h ≤ 0.0203) (S : 𝕄)
    {p g c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 5 / 3)
    (hc : 0 ≤ c) (hc' : c ≤ 3) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let δ := 0.05 + 0.19 * p ^ 2
    ∃ u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡,
      selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ ∧
      selfLTStar ν p g δ c (selfLSFixed b v h S) =
        selfNGColumns S b v u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ selfNGValue ∧
      selfMQStar ν p g δ c (selfLSFixed b v h S) =
        selfNGColumns S b v u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ selfNGDeriv := by
  intro ν δ
  have hx := self_mz_data a ha b v hh hh'
  obtain ⟨⟨a₁, e₁, d₁, b₁, q₁⟩, ⟨a₂, e₂, d₂, b₂, q₂⟩, a₃, e₃, d₃, b₃, q₃⟩ :=
    self_na_full hp hp' hg hg' hc hc'
  have hr : -6.786 ≤ selfLPP (-6.99) 2.255 p g δ := by
    dsimp only [selfLPP, δ]
    linarith only [hp, hg, sq_nonneg p]
  obtain ⟨u₁, u₂, hu₁, hu₂, hu, hu'⟩ := self_ng_row hx.1 _ _ _ _
    (fun hx hy hz => self_nf_yb a₁ e₁ d₁ b₁ q₁ hx hy hz)
    (fun hx hy hz => self_nf_yv a₁ e₁ d₁ b₁ q₁ hx hy hz)
  obtain ⟨v₁, v₂, hv₁, hv₂, hv, hv'⟩ := self_ng_row hx.2.1 _ _ _ _
    (fun hx hy hz => self_nf_db a₁ e₁ d₁ b₁ q₁ hx hy hz)
    (fun hx hy hz => self_nf_dv a₁ e₁ d₁ b₁ q₁ hx hy hz)
  obtain ⟨j₁, j₂, hj₁, hj₂, hj, hj'⟩ := self_ng_row hx.2.2.1 _ _ _ _
    (fun hx hy hz => self_nf_ab a₂ e₂ d₂ b₂ q₂ hr hx hy hz)
    (fun hx hy hz => self_nf_av a₂ e₂ d₂ b₂ q₂ hx hy hz)
  obtain ⟨k₁, k₂, hk₁, hk₂, hk, hk'⟩ := self_ng_row hx.2.2.2 _ _ _ _
    (fun hx hy hz => self_nf_nb a₃ e₃ d₃ b₃ q₃ hx hy hz)
    (fun hx hy hz => self_nf_nv a₃ e₃ d₃ b₃ q₃ hx hy hz)
  refine ⟨u₁, u₂, v₁, v₂, j₁, j₂, k₁, k₂, ⟨hu₁, hu₂, hv₁, hv₂, hj₁, hj₂, hk₁, hk₂⟩,
    ?_, ?_⟩
  · funext t
    refine (self_ng_columns a ha b v h S p g δ c t hx).trans ?_
    simp only [selfNGColumns, δ, hu, hv, hj, hk]
  · funext t
    refine (self_ng_deriv_columns a ha b v h S p g δ c t hx).trans ?_
    simp only [selfNGColumns, δ, hu', hv', hj', hk']

end HarmonicMap
