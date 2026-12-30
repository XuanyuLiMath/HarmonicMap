module

public import HarmonicMap.Defs.SelfLM
import HarmonicMap.SixSphere.SelfLAProductSplit
import HarmonicMap.SixSphere.SelfModeOrthogonality

/-!
# Tangential source on the angular quadratic

III.6B.3 of `main.tex`. The tangential product has zero contraction,
so neither scalar embedding contributes to its pairing with the field.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The tangential test on a quadratic field pairs only with the tangential column.
The cancellation uses the degree condition on the test alone. -/
theorem self_ls_orthogonal (M : 𝕄) (a : 𝔽) {B : 𝓑}
    (_hm : ∀ i, B i ∈ sphericalHarmonic 5 2) :
    selfLBB M a B = ∑ i, ⟪selfLATangent M a i, selfLMTangent B i⟫ := by
  obtain ⟨-, -, hn, hz⟩ := self_la_tangent_split M a
  have he (r : ℝ) (φ : 𝓛) :
      (∑ i, ⟪selfLATangent M a i, selfModeEmbed 2 r φ i⟫) = 0 := by
    calc
      _ = ∑ i, ⟪selfModeEmbed 2 r φ i, selfLATangent M a i⟫ :=
        sum_congr rfl fun _ _ => real_inner_comm _ _
      _ = 0 := by rw [self_mode_embed_pair hn, hz, inner_zero_right, mul_zero]
  simp only [selfLBB, selfLMTangent, inner_sub_right, inner_add_right,
    sum_sub_distrib, sum_add_distrib, he, add_zero, sub_zero]

end HarmonicMap
