module

public import HarmonicMap.SixSphere.SelfLTSources
public import HarmonicMap.SixSphere.SelfLSIdentities
public import HarmonicMap.SixSphere.SelfLSContinuous

/-!
# Eliminating the quadratic angular field

III.6B.3 of `main.tex`. The left side keeps both costs
and the interaction of the varying source with the minimizer
of the fixed part. No radial coefficients of the original
quadratic remain.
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

/-- The angular elimination for the fixed and varying sources (EV9) and (6A.3). -/
theorem self_lt_eliminate (a : 𝔼) (ha : ‖a‖ = 1)
    (b v : 𝔽) (h₀ : ℝ) (S₀ : 𝕄) {h h' : ℝ → ℝ} {S N S' N' : ℝ → 𝕄} {B : ℝ → 𝓑}
    (hh : ContinuousOn h (Icc (-1) 1)) (hs : ContinuousOn S (Icc (-1) 1))
    (hn : ContinuousOn N (Icc (-1) 1)) (hh' : ContinuousOn h' (Icc (-1) 1))
    (hs' : ContinuousOn S' (Icc (-1) 1)) (hn' : ContinuousOn N' (Icc (-1) 1))
    (hb : ContinuousOn B (Icc (-1) 1)) (hB : ∀ t i, B t i ∈ sphericalHarmonic 5 2)
    {p g m : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hg : 0 ≤ g)
    (hg' : g < 5 / 3) (hm : m < 0.243) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * m - 6.72) 0
    let U := selfLSFixed b v h₀ S₀
    let V := fun t => selfLSSource b v (h t) (S t) (N t) (h' t) (S' t) (N' t) t
    let W := fun t => selfLDSource b v (h t) (S t) (N t) (h' t) (S' t) (N' t) t (B t)
    (-selfLTFixed ν p g δ c U) / 4 + (∫ t, selfLSPair (V t) (selfLTStar ν p g δ c U t) ∂ν) -
      selfLTVariable ν p g δ c V / 4 ≤
      selfLPBound ν p g δ c B + (∫ t, selfLCLow b v h₀ S₀ t (B t) ∂ν) + (∫ t, W t ∂ν) := by
  intro ν δ c U V W
  have hu := self_ls_fixed_continuous b v h₀ S₀
  have hv := self_ls_source_continuous b v hh hs hn hh' hs' hn'
  have hx := self_ls_components hb
  unfold W
  simp_rw [fun t => self_ls_fixed b v h₀ S₀ t (hB t),
    fun t => self_ls_source b v (h t) (S t) (N t) (h' t) (S' t) (N' t) t (hB t)]
  exact self_lt_sources a ha hu hv hx hp hp' hg hg' hm

end HarmonicMap
