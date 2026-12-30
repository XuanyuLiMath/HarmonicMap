module

public import HarmonicMap.SixSphere.SelfTransverseTangent
import HarmonicMap.SixSphere.SelfChainSpan
import HarmonicMap.SixSphere.SelfModeSelection

/-!
# The remaining tangential space in (TM)

III.2C.3, `main.tex` lines 11420–11440. A tangential field of degree `i` whose axial component
vanishes as an L² function is orthogonal to all residuals.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem residual_scaled (a : 𝔽) (i p : ℕ) (x : 𝓛)
    (he : selfModeAxial a (selfChainLift a p i x) =
      selfTransverseA i p • selfChainRaise a i p x +
      selfTransverseN i p • selfChainTangent a i p x +
      selfTransverseL i p • selfChainLower a i p x) :
    selfChainResidual a i p x = selfTransverseN i p • selfChainTangent a i p x := by
  have h (b c d : Fin 6 → 𝓛) : b + c + d - (b + d) = c := by
    exact sub_eq_iff_eq_add.mpr ((add_right_comm b c d).trans (add_comm (b + d) c))
  exact (congrArg (· - (selfTransverseA i p • selfChainRaise a i p x +
    selfTransverseL i p • selfChainLower a i p x)) he).trans (h _ _ _)

/-- Scalar coordinate of the axial component of a tangent vector. -/
theorem self_transverse_coordinate {a : 𝔽} (ha : ‖a‖ = 1) {i p : ℕ}
    {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i)
    (hz : selfModeContract b = 0) (hp : p ≤ i) {x : 𝓛} (hx : x ∈ selfChainBase a p) :
    ⟪selfChainLift a p i x, selfModeAxis a b⟫ =
      selfTransverseN i p * ∑ k, ⟪selfChainTangent a i p x k, b k⟫ := by
  rw [← self_transverse_residual_pair hb hz, residual_scaled a i p x
    (self_transverse_expansion ha hp hx)]
  simp only [Pi.smul_apply, real_inner_smul_left, ← mul_sum]

/-- Tangents with zero axial component are orthogonal to every normalized coordinate. -/
theorem self_transverse_orthogonal {a : 𝔽} {i : ℕ}
    {b : Fin 6 → 𝓛} (hb : ∀ k, b k ∈ sphericalHarmonic 5 i)
    (hz : selfModeContract b = 0) (h : selfModeAxis a b = 0) (p : ℕ) (x : 𝓛) :
    (∑ k, ⟪selfChainTangent a i p x k, b k⟫) = 0 := by
  simp only [selfChainTangent, Pi.smul_apply, real_inner_smul_left, ← mul_sum,
    self_transverse_residual_pair hb hz, h, inner_zero_right, mul_zero]

end HarmonicMap
