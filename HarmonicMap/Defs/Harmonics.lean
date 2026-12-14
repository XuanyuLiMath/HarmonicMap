module

public import HarmonicMap.Defs.Sphere
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Spherical harmonics on `S^d`

`main.tex` lines 324–339 ("Round harmonics"). For the normalized sphere measure:

* `sphericalEigenvalue d j = j (j + d - 1)` is the eigenvalue `λ_j` of `-Δ_S` on degree-`j`
  harmonics;
* `sphericalHarmonic d j` is the degree-`j` spherical-harmonic subspace of `L²(S^d)`: the span of
  restrictions of harmonic homogeneous polynomials of degree `j` (constants for `j = 0`, linear
  forms for `j = 1`);
* `harmonicComponentSq d j g = ‖Π_j g‖²`, the `L²` energy of the degree-`j` component of the
  restriction of `g` (defined as `0` when the restriction is not in `L²`).

Stated for general `d`, reused for `d = 4, 5, 6`.
-/

open MeasureTheory Metric

@[expose] public section

namespace HarmonicMap

/-- The spherical eigenvalue `λ_j = j (j + d - 1)` of `-Δ_S` on degree-`j` harmonics. -/
def sphericalEigenvalue (d j : ℕ) : ℝ := (j : ℝ) * ((j : ℝ) + (d : ℝ) - 1)

/-- The degree-`j` spherical-harmonic subspace of `L²(S^d)`: the span of restrictions of harmonic
homogeneous polynomials of degree `j`. -/
noncomputable def sphericalHarmonic (d j : ℕ) :
    Submodule ℝ (Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :=
  Submodule.span ℝ
    { φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) |
        ∃ P : MvPolynomial (Fin (d + 1)) ℝ,
          P.IsHomogeneous j ∧
          (∑ i, (MvPolynomial.pderiv i) ((MvPolynomial.pderiv i) P)) = 0 ∧
          φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))]
            fun ξ => MvPolynomial.eval (fun i => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i) P }

/-- Degree-`j` spherical harmonics form a finite-dimensional space. -/
instance sphericalHarmonic.instFiniteDimensional (d j : ℕ) :
    FiniteDimensional ℝ (sphericalHarmonic d j) := by
  sorry

/-- `‖Π_j g‖²`: the `L²` energy of the degree-`j` harmonic component of the restriction of `g`
to `S^d` (`0` if the restriction is not square integrable). -/
noncomputable def harmonicComponentSq (d j : ℕ) (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) : ℝ := by
  classical
  exact
    if h : MemLp (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) 2
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) then
      ‖(sphericalHarmonic d j).orthogonalProjectionOnto (h.toLp _)‖ ^ 2
    else 0


/-- Restriction of polynomials to the unit sphere, as an `ℝ`-algebra homomorphism into
`C(S^d, ℝ)`. -/
noncomputable def sphereRestrict (d : ℕ) :
    MvPolynomial (Fin (d + 1)) ℝ →ₐ[ℝ]
      C(↥(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1), ℝ) :=
  MvPolynomial.aeval (fun i =>
    (⟨fun ξ => (ξ : EuclideanSpace ℝ (Fin (d + 1))) i, by fun_prop⟩ :
      C(↥(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1), ℝ)))

end HarmonicMap
