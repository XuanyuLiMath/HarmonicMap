module

public import HarmonicMap.Defs.Harmonics
public import HarmonicMap.Defs.Calculus
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Analysis.L2Parseval
public import HarmonicMap.Sphere.RoundHarmonics
public import HarmonicMap.Sphere.Green
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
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
open scoped ContDiff RealInnerProductSpace Laplacian

@[expose] public section

namespace HarmonicMap

/-- Distinct degrees with equal eigenvalues only occur for `d = 0`, `{i, j} = {0, 1}`. -/
theorem sphericalEigenvalue_eq_imp (d : ℕ) {i j : ℕ} (hij : i ≠ j)
    (h : sphericalEigenvalue d i = sphericalEigenvalue d j) : d = 0 ∧ i + j = 1 := by
  sorry

/-- Harmonic homogeneous polynomials of distinct degrees are `L²(S^d)`-orthogonal. -/
theorem harmonicPoly_integral_orthogonal (d : ℕ) {i j : ℕ} (hij : i ≠ j)
    (P Q : MvPolynomial (Fin (d + 1)) ℝ)
    (hP : P.IsHomogeneous i)
    (hP' : (∑ k, (MvPolynomial.pderiv k) ((MvPolynomial.pderiv k) P)) = 0)
    (hQ : Q.IsHomogeneous j)
    (hQ' : (∑ k, (MvPolynomial.pderiv k) ((MvPolynomial.pderiv k) Q)) = 0) :
    ∫ ξ, MvPolynomial.eval (fun k => (ξ : EuclideanSpace ℝ (Fin (d + 1))) k) P
        * MvPolynomial.eval (fun k => (ξ : EuclideanSpace ℝ (Fin (d + 1))) k) Q
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  sorry

/-- Spherical harmonics of distinct degrees are `L²`-orthogonal. -/
theorem sphericalHarmonic_orthogonalFamily (d : ℕ) :
    OrthogonalFamily ℝ (fun j => sphericalHarmonic d j)
      (fun j => (sphericalHarmonic d j).subtypeₗᵢ) := by
  sorry

/-- Polynomial restrictions separate the points of `S^d`. -/
theorem sphereRestrict_range_separatesPoints (d : ℕ) :
    ((sphereRestrict d).range).SeparatesPoints := by
  sorry

/-- The `L²` class of every polynomial restriction lies in the span of the spherical harmonics
(Fischer decomposition `P = H + |x|² Q` and `|x|² = 1` on `S^d`). -/
theorem sphereRestrict_toLp_mem_iSup (d : ℕ) (P : MvPolynomial (Fin (d + 1)) ℝ) :
    ContinuousMap.toLp (E := ℝ) 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
        (sphereRestrict d P)
      ∈ ⨆ j, sphericalHarmonic d j := by
  sorry

/-- Completeness of spherical harmonics: their span is dense in `L²(S^d)`. -/
theorem sphericalHarmonic_iSup_dense (d : ℕ) :
    (⨆ j, sphericalHarmonic d j).topologicalClosure = ⊤ := by
  sorry

/-- Degree-0 spherical harmonics are the constants. -/
theorem sphericalHarmonic_zero_eq (d : ℕ) :
    sphericalHarmonic d 0
      = Submodule.span ℝ
          {(MeasureTheory.memLp_const (1 : ℝ)).toLp
            (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => (1 : ℝ))} := by
  sorry

/-- Degree-1 spherical harmonics are the restrictions of linear forms `ξ ↦ ⟪ξ, a⟫`. -/
theorem sphericalHarmonic_one_eq (d : ℕ) :
    sphericalHarmonic d 1 =
      Submodule.span ℝ
        { φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) |
            ∃ a : EuclideanSpace ℝ (Fin (d + 1)),
              φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
                fun ξ => ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ } := by
  sorry

/-- `L²` Parseval on `S^d`: the component energies sum to `∫ g²`. -/
theorem sphere_l2_parseval (d : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    HasSum (fun j => harmonicComponentSq d j g)
      (∫ ξ, ‖g ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  sorry

/-- Self-adjoint eigenvalue relation: the degree-`j` projection of `-Δ (homExt g)` restricted to
`S^d` is `λ_j` times the degree-`j` projection of `g`. -/
theorem sphere_dirichlet_eigencomponent (d j : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (hh : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => -Δ (homExt g) ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
    (hg2 : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :
    (sphericalHarmonic d j).orthogonalProjectionOnto (hh.toLp _)
      = sphericalEigenvalue d j •
          (sphericalHarmonic d j).orthogonalProjectionOnto (hg2.toLp _) := by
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
