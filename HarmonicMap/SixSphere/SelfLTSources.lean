module

public import HarmonicMap.SixSphere.SelfLTJoin
public import HarmonicMap.SixSphere.SelfLTPair
public import HarmonicMap.SixSphere.SelfLTStar
public import HarmonicMap.SixSphere.SelfLQTable
public import HarmonicMap.SixSphere.SelfLRSources

/-!
# The two-source estimate for the three angular columns

III.6B.3 of `main.tex`. Apply the three sets of inverse
parameters to the same split of each source. The shifted
quadratic occurs with its sign in the middle term.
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

/-- Eliminate the three radial columns before estimating the two costs in (EV7) and (EV10). -/
theorem self_lt_sources (a : 𝔼) (ha : ‖a‖ = 1) {u v x : ℝ → 𝓢}
    (hu : ContinuousOn u (Icc (-1) 1)) (hv : ContinuousOn v (Icc (-1) 1))
    (hx : ContinuousOn x (Icc (-1) 1))
    {p g m : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hg : 0 ≤ g)
    (hg' : g < 5 / 3) (hm : m < 0.243) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * m - 6.72) 0
    (-selfLTFixed ν p g δ c u) / 4 +
      (∫ t, selfLSPair (v t) (selfLTStar ν p g δ c u t) ∂ν) - selfLTVariable ν p g δ c v / 4 ≤
    selfLTForm ν p g δ c x +
      (∫ t, selfLSPair (u t) (x t) ∂ν) + (∫ t, selfLSPair (v t) (x t) ∂ν) := by
  intro ν δ c
  obtain ⟨hy, hz, hn⟩ := self_lq_table hp hp' hg hg' hm
  have h₀ := self_lr_sources a ha hu.fst hv.fst hx.fst hy
  have h₁ := self_lr_sources a ha hu.snd.fst hv.snd.fst hx.snd.fst hz
  have h₂ (i : Fin 6) := self_lr_sources a ha (continuousOn_pi.mp hu.snd.snd i)
    (continuousOn_pi.mp hv.snd.snd i) (continuousOn_pi.mp hx.snd.snd i) hn
  have hs := (self_lt_star ν p g δ c u).continuousOn (s := Icc (-1) 1)
  unfold ν at hs ⊢
  rw [(self_lt_pair a ha hv hs).2, (self_lt_pair a ha hu hx).2, (self_lt_pair a ha hv hx).2]
  exact self_lt_join h₀ h₁ h₂

end HarmonicMap
