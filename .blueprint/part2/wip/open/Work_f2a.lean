module

public import HarmonicMap.Sphere.CurrentOperator
public import HarmonicMap.Sphere.LadderPolar
public import HarmonicMap.Sphere.QuadraticMoment
public import HarmonicMap.Sphere.HarmonicPoly
public import HarmonicMap.Analysis.L2Parseval

open MeasureTheory Metric MvPolynomial
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "μS" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

set_option maxHeartbeats 600000 in
/-- (F2a) For a harmonic polynomial `P` of degree two on `ℝ⁷`,
`11 ∫ ξ_i ξ_j P² = δ_ij ∫ P² + (2/9) ∫ ∂_i P ∂_j P`. -/
theorem quadratic_moment_pderiv {i j : Fin 7} {P : MvPolynomial (Fin 7) ℝ}
    (hP : P.IsHomogeneous 2)
    (hP' : (∑ l, (MvPolynomial.pderiv l) ((MvPolynomial.pderiv l) P)) = 0) :
    11 * ∫ ξ, (ξ : 𝔼 6) i * (ξ : 𝔼 6) j
          * MvPolynomial.eval (fun l => (ξ : 𝔼 6) l) P ^ 2 ∂μS
      = (if i = j then ∫ ξ, MvPolynomial.eval (fun l => (ξ : 𝔼 6) l) P ^ 2 ∂μS else 0)
        + 2 / 9 * ∫ ξ, MvPolynomial.eval (fun l => (ξ : 𝔼 6) l) (MvPolynomial.pderiv i P)
          * MvPolynomial.eval (fun l => (ξ : 𝔼 6) l) (MvPolynomial.pderiv j P) ∂μS := by
  obtain ⟨φ, hφm, hφ⟩ := exists_mem_of_harmonicPoly (d := 6) (j := 2) hP hP'
  -- `φ` is the `L²` class of `P`, of degree two.
  -- the coefficient a.e. identities for `sphereMul i φ` and `degreeStep 1 i φ`
  have hmul : ∀ b : Fin 7, ⇑(sphereMul 6 (EuclideanSpace.single b 1) φ)
      =ᵐ[μS] fun ξ => (ξ : 𝔼 6) b * MvPolynomial.eval (fun l => (ξ : 𝔼 6) l) P := fun b => by
    filter_upwards [coeFn_sphereMul 6 (EuclideanSpace.single b 1) φ, hφ] with ξ h1 h2
    rw [h1, h2, EuclideanSpace.inner_single_right]; simp
  have hds : ∀ b : Fin 7, ⇑(degreeStep 6 1 b φ)
      =ᵐ[μS] fun ξ => (1 / 9 : ℝ) * MvPolynomial.eval (fun l => (ξ : 𝔼 6) l)
        (MvPolynomial.pderiv b P) := fun b => by
    have h := degreeStep_ae_eq_pderiv (d := 6) (l := 1) b hP hP' hφ
    filter_upwards [h] with ξ hξ
    rw [← hξ]; push_cast; ring
  -- `∫ ξ_i ξ_j P² = ⟨sphereMul i φ, sphereMul j φ⟩`
  have hXX : (∫ ξ, (ξ : 𝔼 6) i * (ξ : 𝔼 6) j
        * MvPolynomial.eval (fun l => (ξ : 𝔼 6) l) P ^ 2 ∂μS)
      = ⟪sphereMul 6 (EuclideanSpace.single i 1) φ, sphereMul 6 (EuclideanSpace.single j 1) φ⟫ := by
    rw [inner_eq_integral_of_aeeq _ _ (hmul i) (hmul j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_); ring
  -- `⟨ds1 i, ds1 j⟩ = (1/81) ∫ ∂iP ∂jP`
  have hdsint : ⟪degreeStep 6 1 i φ, degreeStep 6 1 j φ⟫
      = (1 / 81 : ℝ) * ∫ ξ, MvPolynomial.eval (fun l => (ξ : 𝔼 6) l) (MvPolynomial.pderiv i P)
          * MvPolynomial.eval (fun l => (ξ : 𝔼 6) l) (MvPolynomial.pderiv j P) ∂μS := by
    rw [inner_eq_integral_of_aeeq _ _ (hds i) (hds j), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_); ring
  -- `⟨φ, φ⟩ = ∫ P²`
  have hφφ : ⟪φ, φ⟫ = ∫ ξ, MvPolynomial.eval (fun l => (ξ : 𝔼 6) l) P ^ 2 ∂μS := by
    rw [inner_eq_integral_of_aeeq _ _ hφ hφ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_); simp only [sq]
  sorry

end HarmonicMap
