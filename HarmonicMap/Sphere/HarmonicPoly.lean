module

public import HarmonicMap.Sphere.Parseval

/-!
# Harmonic polynomials and the spherical-harmonic spaces

Elements of `sphericalHarmonic d j` are restrictions of harmonic homogeneous polynomials of
degree `j`, and
`⟨x, e⟩ P = G + |x|² Q` for `P` harmonic (`main.tex` lines 328–339 and 586–592).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace ENNReal

@[expose] public section

namespace HarmonicMap

/-- A degree-`j` spherical harmonic is the restriction of one harmonic homogeneous polynomial. -/
theorem exists_harmonicPoly_of_mem {d j : ℕ}
    {φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hφ : φ ∈ sphericalHarmonic d j) :
    ∃ P : MvPolynomial (Fin (d + 1)) ℝ, P.IsHomogeneous j ∧
      (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0 ∧
      φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
        fun ξ => MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P := by
  sorry

/-- `⟨x, e⟩ P = G + |x|² Q` with `G`, `Q` harmonic of degrees `l + 2`, `l`, for `P` harmonic of
degree `l + 1` (`main.tex` lines 328–339 and 586–592). -/
theorem exists_inner_mul_harmonicPoly {d l : ℕ} (e : EuclideanSpace ℝ (Fin (d + 1)))
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P.IsHomogeneous (l + 1))
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0) :
    ∃ G Q : MvPolynomial (Fin (d + 1)) ℝ, G.IsHomogeneous (l + 2) ∧
      (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) G)) = 0 ∧ Q.IsHomogeneous l ∧
      (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) Q)) = 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin (d + 1)),
        ⟪x, e⟫ * MvPolynomial.eval (fun i => x i) P
          = MvPolynomial.eval (fun i => x i) G + ‖x‖ ^ 2 * MvPolynomial.eval (fun i => x i) Q := by
  sorry

/-- The restriction of a harmonic homogeneous polynomial of degree `j`, as an element of
`sphericalHarmonic d j`. -/
theorem exists_mem_of_harmonicPoly {d j : ℕ} {P : MvPolynomial (Fin (d + 1)) ℝ}
    (hP : P.IsHomogeneous j)
    (hP' : (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0) :
    ∃ φ ∈ sphericalHarmonic d j, φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
      fun ξ => MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P := by
  sorry

end HarmonicMap
