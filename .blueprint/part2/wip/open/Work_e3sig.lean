module

public import P2.Work_e3t

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The Dirichlet energy of the polynomial test field is the weighted sum of the component
masses. -/
theorem test_energy {N : ℕ} {P : ℕ → MvPolynomial (Fin 7) ℝ}
    (hP : ∀ i, (P i).IsHomogeneous (2 * i + 1))
    (hP' : ∀ i, (∑ k, (MvPolynomial.pderiv k) ((MvPolynomial.pderiv k) (P i))) = 0)
    {ψ : ℕ → 𝓛 6} (hψ : ∀ i, ψ i ∈ sphericalHarmonic 6 (2 * i + 1))
    (hψP : ∀ i, ψ i =ᵐ[sphereMeasure (𝔼 6)]
      fun ξ => MvPolynomial.eval (fun j => (ξ : 𝔼 6) j) (P i)) :
    (∫ ξ, gradNormSq (homExt fun x => ∑ i ∈ Finset.range N,
          MvPolynomial.eval (fun j => x j) (P i)) ξ ∂(sphereMeasure (𝔼 6)))
      = ∑ i ∈ Finset.range N, sphericalEigenvalue 6 (2 * i + 1) * ‖ψ i‖ ^ 2 := by
  sorry

end HarmonicMap
