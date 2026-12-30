module

public import HarmonicMap.Defs.SelfLMForm
public import HarmonicMap.SixSphere.SelfLMPoint
public import HarmonicMap.SixSphere.SelfLMSplit
public import HarmonicMap.SixSphere.SelfLLSum

/-!
# Summing the three tangent inequalities

III.6B.2 of `main.tex`. Use the same angular decomposition for
the derivative as for the value. Only the two squared norms of
the lowering column enter the shifted squares.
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

/-- The pointwise comparison after the pure costs and the potential of (EV3). -/
theorem self_lm_compare {p g δ c τ t : ℝ} {B T : 𝓑}
    (hp : 0 ≤ p) (hg : 0 ≤ g) (ht : 0 < 1 - t ^ 2)
    (hm : ∀ i, B i ∈ sphericalHarmonic 5 2) (hm' : ∀ i, T i ∈ sphericalHarmonic 5 2) :
    selfLMForm p g δ c τ t B T ≤
      selfECForm p (Real.sqrt (1 - t ^ 2)) g δ c B T + selfLCPure B T -
      τ * ((∑ i, ‖T i‖ ^ 2) + (1 - 6 * t ^ 2) * (∑ i, ‖B i‖ ^ 2)) := by
  have hb := (self_lm_split hm).2.2.2
  have hd := (self_lm_split hm').2.2.2
  dsimp only [selfLMForm, selfECForm, selfLCPure]
  rw [hb, hd, ← self_ll_sum]
  exact self_lm_point hp hg ht (sq_nonneg _) (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

end HarmonicMap
