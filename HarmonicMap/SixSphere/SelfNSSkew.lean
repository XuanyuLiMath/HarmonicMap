module

public import HarmonicMap.Defs.SelfNI
public import HarmonicMap.SixSphere.SelfLIOperator
public import HarmonicMap.SixSphere.SelfOCFiveOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Skew source estimates for (FI17)

III.7B.8 of `main.tex`. The skew projection of an elementary tensor
costs at most 0.708 times the product of the two lengths. Applying this
estimate to the two terms in the D row gives the factor 0.013.
-/

open Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The skew test gains a factor of at most 0.708 over the full tensor norm. -/
theorem self_ns_skew (N : 𝕄) (hn : Nᵀ = -N) (a b : 𝔽) :
    |⟪a, toEuclideanLin N b⟫| ≤ 0.708 * ‖N‖ * ‖a‖ * ‖b‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  linarith only [self_oc_five_skew a b N hn, sq_nonneg (⟪a, b⟫ * ‖N‖),
    sq_nonneg (‖N‖ * ‖a‖ * ‖b‖)]

/-- Bound the D row after applying the symmetric mean to either input. -/
theorem self_ns_d (S N : 𝕄) (hs : Sᵀ = S) (h₀ : S.trace = 0)
    (hp : 52 * ‖S‖ / 6.85 ≤ 1) (hn : Nᵀ = -N) (a b : 𝔽) :
    |selfNISkew S N a b| ≤ 0.013 * ‖N‖ * ‖a‖ * ‖b‖ := by
  have h (x y : 𝔽) : |⟪toEuclideanLin S x, toEuclideanLin N y⟫| ≤
      0.708 * ‖N‖ * (0.1203 * ‖x‖) * ‖y‖ := by
    apply (self_ns_skew N hn (toEuclideanLin S x) y).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg y)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (self_li_operator S hs h₀ x).trans
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hp) (norm_nonneg x)
  unfold selfNISkew
  have h₁ := abs_le.mp (h a b)
  have h₂ := abs_le.mp (h b a)
  have h₃ : 0 ≤ ‖N‖ * ‖a‖ * ‖b‖ := by positivity
  exact abs_le.mpr ⟨by linarith only [h₁.1, h₂.2, h₃], by linarith only [h₁.2, h₂.1, h₃]⟩

end HarmonicMap
