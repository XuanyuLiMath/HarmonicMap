module

public import P2.Work_e3e

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- **E3.** A test field whose energy is the weighted component mass and whose Dirichlet pairing
with each linear coordinate is the sum of the two neighbouring directional steps. -/
theorem exists_test_function {N : ℕ} {ψ : ℕ → 𝓛 6}
    (hψ : ∀ i, ψ i ∈ sphericalHarmonic 6 (2 * i + 1)) :
    ∃ y : (𝔼 6) → ℝ, ContDiffOn ℝ ∞ (homExt y) {0}ᶜ ∧
      (∫ ξ, gradNormSq (homExt y) ξ ∂(sphereMeasure (𝔼 6))
        = ∑ i ∈ Finset.range N, sphericalEigenvalue 6 (2 * i + 1) * ‖ψ i‖ ^ 2) ∧
      (∀ (w : (𝔼 6) → ℝ) (a : 𝔼 6), ContDiffOn ℝ ∞ (homExt w) {0}ᶜ →
        ∫ ξ, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ)) (homExt y) ξ ∂(sphereMeasure (𝔼 6))
          = ∑ i ∈ Finset.range N,
            ((2 * (i : ℝ) + 6)
                * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i) fun ξ => w ξ), ψ i⟫
              - (2 * (i : ℝ) + 1)
                * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i + 2) fun ξ => w ξ),
                    ψ i⟫)) := by
  choose P hP hP' hψP using fun i => exists_harmonicPoly_of_mem (hψ i)
  refine ⟨fun x => ∑ i ∈ Finset.range N, MvPolynomial.eval (fun j => x j) (P i), ?_, ?_, ?_⟩
  · exact ContDiffOn.sum fun i _ => contDiffOn_homExt_evalPoly 6 (P i)
  · exact test_energy hP hP' hψ hψP
  · exact fun w a hw => test_pairing hP hP' hψ hψP hw a

end HarmonicMap
