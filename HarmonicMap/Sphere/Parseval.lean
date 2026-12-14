module

public import HarmonicMap.Defs.Harmonics
public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Analysis.L2Parseval
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Parseval identities for spherical harmonics

`main.tex` lines 324–339: for a smooth `g` on `S^d`, `∫ g² = ∑_j ‖Π_j g‖²` and
`∫ |∇g|² = ∑_j λ_j ‖Π_j g‖²` (extrinsic gradient of the degree-0 extension); `Π₀ g = 0` and
`Π₁ g = 0` when `g` is orthogonal to constants, respectively to linear forms; `λ_j ≥ 2(d + 1)`
for `j ≥ 2`. General `d`.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- Spherical harmonics of distinct degrees are `L²`-orthogonal. -/
theorem sphericalHarmonic_orthogonalFamily (d : ℕ) :
    OrthogonalFamily ℝ (fun j => sphericalHarmonic d j)
      (fun j => (sphericalHarmonic d j).subtypeₗᵢ) := by
  sorry

/-- Completeness of spherical harmonics: their span is dense in `L²(S^d)`. -/
theorem sphericalHarmonic_iSup_dense (d : ℕ) :
    (⨆ j, sphericalHarmonic d j).topologicalClosure = ⊤ := by
  sorry

/-- `L²` Parseval on `S^d`: the component energies sum to `∫ g²`. -/
theorem sphere_l2_parseval (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    HasSum (fun j => harmonicComponentSq d j g)
      (∫ ξ, ‖g ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  sorry

/-- Dirichlet Parseval on `S^d`: `∑_j λ_j ‖Π_j g‖² = ∫ |∇ homExt g|²`. -/
theorem sphere_dirichlet_parseval (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    HasSum (fun j => sphericalEigenvalue d j * harmonicComponentSq d j g)
      (∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  sorry

/-- `Π₀ g = 0` when `∫ g = 0`. -/
theorem harmonicComponentSq_zero_eq_zero (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    harmonicComponentSq d 0 g = 0 := by
  sorry

/-- `Π₁ g = 0` when `∫ ⟪ξ, a⟫ g = 0` for every `a`. -/
theorem harmonicComponentSq_one_eq_zero (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (h1 : ∀ a : EuclideanSpace ℝ (Fin (d + 1)),
      ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • g ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) :
    harmonicComponentSq d 1 g = 0 := by
  sorry

/-- Component energies are nonnegative. -/
theorem harmonicComponentSq_nonneg (d j : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) :
    0 ≤ harmonicComponentSq d j g := by
  sorry

/-- `λ_j ≥ λ₂ = 2(d + 1)` for `j ≥ 2`. -/
theorem sphericalEigenvalue_ge (d : ℕ) {j : ℕ} (hj : 2 ≤ j) :
    2 * ((d : ℝ) + 1) ≤ sphericalEigenvalue d j := by
  sorry

end HarmonicMap
