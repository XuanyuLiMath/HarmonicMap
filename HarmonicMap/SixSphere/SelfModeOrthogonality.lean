module

public import HarmonicMap.Defs.SelfTransverse
import HarmonicMap.SixSphere.SelfModeOrthogonal

/-!
# Pairing a transverse residual with a tangent vector

III.2C.3, `main.tex` lines 11380–11440. The scalar embeddings are
orthogonal to every tangential field of their degree. Thus only the
axial term remains when pairing the residual with such a field.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)


/-- Vector pairing with an axial field reduces to a scalar pairing. -/
theorem self_mode_axial_pair (a : 𝔽) (φ : 𝓛) (b : Fin 6 → 𝓛) :
    (∑ k, ⟪selfModeAxial a φ k, b k⟫) = ⟪φ, selfModeAxis a b⟫ := by
  simp only [selfModeAxial, selfModeAxis, inner_sum, real_inner_smul_left,
    real_inner_smul_right]

/-- The adjoint of the normalized embedding at a nonzero factor is contraction
divided by that factor. The total division convention covers zero as well. -/
theorem self_mode_embed_pair {i : ℕ} {b : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 i) (φ : 𝓛) (r : ℝ) :
    (∑ k, ⟪selfModeEmbed i r φ k, b k⟫) = r⁻¹ * ⟪φ, selfModeContract b⟫ :=
  self_mode_pair hb φ r⁻¹

/-- The adjoint of the unnormalized tangential residual on tangential fields. -/
theorem self_transverse_residual_pair {i : ℕ} {b : Fin 6 → 𝓛}
    (hb : ∀ k, b k ∈ sphericalHarmonic 5 i) (hz : selfModeContract b = 0)
    (a : 𝔽) (p : ℕ) (x : 𝓛) :
    (∑ k, ⟪selfChainResidual a i p x k, b k⟫) =
      ⟪selfChainLift a p i x, selfModeAxis a b⟫ := by
  have hL : (∑ k, ⟪selfChainLower a i p x k, b k⟫) = 0 := by
    unfold selfChainLower
    split
    · rw [self_mode_embed_pair hb, hz, inner_zero_right, mul_zero]
    · simp
  simp only [selfChainResidual, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, inner_sub_left,
    inner_add_left, real_inner_smul_left, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [hL, selfChainRaise, self_mode_embed_pair hb, hz, inner_zero_right,
    self_mode_axial_pair]
  simp only [mul_zero, add_zero, sub_zero]

end HarmonicMap
