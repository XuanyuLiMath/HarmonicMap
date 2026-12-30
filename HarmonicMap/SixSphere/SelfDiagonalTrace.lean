module

public import HarmonicMap.SixSphere.MatchedTest
public import HarmonicMap.SixSphere.TestLinear

/-!
# The adjoint of a diagonal map on the link

III.1.5 of `main.tex`. For a map that is diagonal in the matched frames, the mean square of the
adjoint applied to the link is the weighted sum of the second moments of its components.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α z : Fin 7 → ℝ}

/-- Integral of the diagonal adjoint in an arbitrary target basis. -/
theorem self_diag_adjoint (hu : IsSmoothLink 6 6 u)
    {L : 𝔼 →L[ℝ] 𝔼} (hL : ∀ i, L (e i) = z i • f i) :
    ∫ ξ, ‖L.adjoint (u ξ)‖ ^ 2 ∂μ =
      ∑ i, z i ^ 2 * ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun i _ => integrable_sphere_of_continuous 6
    (fun ξ => z i ^ 2 * (⟪u ξ, f i⟫ : ℝ) ^ 2)
    (continuous_const.mul ((cu.inner continuous_const).pow 2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [← e.sum_sq_inner_right (L.adjoint _), ContinuousLinearMap.adjoint_inner_right, hL,
    real_inner_comm (u _), real_inner_smul_right, mul_pow]

end HarmonicMap
