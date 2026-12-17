module

public import HarmonicMap.Defs.HarmonicLadder
public import HarmonicMap.Analysis.L2Parseval
public import HarmonicMap.Sphere.Parseval
public import HarmonicMap.Sphere.Moments

/-!
# Multiplication by a coordinate on `L²(S^d)`

The operator `sphereMul d e` of `HarmonicMap.Defs.HarmonicLadder`: its values, symmetry, norm,
and its action on
constants (`main.tex` lines 576–599).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace ENNReal

@[expose] public section

namespace HarmonicMap

/-- `sphereMul` multiplies by `⟨ξ, e⟩`. -/
theorem coeFn_sphereMul (d : ℕ) (e : EuclideanSpace ℝ (Fin (d + 1)))
    (φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ⇑(sphereMul d e φ) =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
      fun ξ => ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ * φ ξ := by
  sorry

/-- `sphereMul` is symmetric. -/
theorem sphereMul_symm (d : ℕ) (e : EuclideanSpace ℝ (Fin (d + 1)))
    (φ ψ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ⟪sphereMul d e φ, ψ⟫ = ⟪φ, sphereMul d e ψ⟫ := by
  rw [inner_eq_integral_of_aeeq _ _ (coeFn_sphereMul d e φ) Filter.EventuallyEq.rfl,
    inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl (coeFn_sphereMul d e ψ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  ring

/-- `sphereMul` is a contraction for a unit vector. -/
theorem norm_sphereMul_le {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    (φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    ‖sphereMul d e φ‖ ≤ ‖φ‖ := by
  sorry

/-- Degree zero of the ladder: `x · const` is a linear form and `(d + 1) ∫ x² = 1`. -/
theorem sphereMul_mem_of_zero {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    {φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hφ : φ ∈ sphericalHarmonic d 0) :
    sphereMul d e φ ∈ sphericalHarmonic d 1 ∧
      ((d : ℝ) + 1) * ‖sphereMul d e φ‖ ^ 2 = ‖φ‖ ^ 2 := by
  sorry

end HarmonicMap
