module

public import P2.Work_e5c
public import P2.ProjectionParity

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- **The `u ∧ dv` building block of E5.** Pairing the coordinate `u_α` with the gradient of the
`β`-coordinate form of the first harmonic gives the tensor-step sum, scaled by `√s`. -/
theorem integral_u_coord_pairing (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u)
    (α β : Fin (k + 1)) {N : ℕ} {ψ : ℕ → 𝓛 6} {y : (𝔼 6) → ℝ}
    (hpair : ∀ (w : (𝔼 6) → ℝ) (a : 𝔼 6), ContDiffOn ℝ ∞ (homExt w) {0}ᶜ →
      (∫ ξ, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ)) (homExt y) ξ ∂(sphereMeasure (𝔼 6)))
        = ∑ i ∈ Finset.range N,
          ((2 * (i : ℝ) + 6) * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i) fun ξ => w ξ), ψ i⟫
            - (2 * (i : ℝ) + 1)
              * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i + 2) fun ξ => w ξ), ψ i⟫)) :
    (∫ ξ, u ξ α * gradInner
        (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single β 1)⟫ : ℝ))
        (homExt y) ξ ∂(sphereMeasure (𝔼 6)))
      = √(firstHarmonicMass u) * ∑ i ∈ Finset.range N,
          ((2 * (i : ℝ) + 6)
              * ⟪tensorStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) β α, ψ i⟫
            - (2 * (i : ℝ) + 1)
              * ⟪tensorStep (2 * i + 1) (normalizedHarmonic u)
                  (componentClass (2 * i + 2) u) β α, ψ i⟫) := by
  rw [hpair (fun ξ => u ξ α) ((firstHarmonic u).adjoint (EuclideanSpace.single β 1))
      (contDiffOn_homExt_coord hu α), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e1 : harmonicProj 6 (2 * i) (fun ξ => u ξ α) = componentClass (2 * i) u α := rfl
  have e2 : harmonicProj 6 (2 * i + 2) (fun ξ => u ξ α) = componentClass (2 * i + 2) u α := rfl
  rw [e1, e2, dirStep_firstHarmonic_adjoint u hs (2 * i + 1) β,
    dirStep_firstHarmonic_adjoint u hs (2 * i + 1) β, real_inner_smul_left, real_inner_smul_left]
  simp only [tensorStep]
  ring

/-- **The `v ∧ dv` building block of E5 vanishes.** A linear coordinate has no even-degree part, so
its pairing with the test field is zero. -/
theorem integral_linear_coord_pairing_zero (c d : 𝔼 6) {N : ℕ} {ψ : ℕ → 𝓛 6} {y : (𝔼 6) → ℝ}
    (hpair : ∀ (w : (𝔼 6) → ℝ) (a : 𝔼 6), ContDiffOn ℝ ∞ (homExt w) {0}ᶜ →
      (∫ ξ, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ)) (homExt y) ξ ∂(sphereMeasure (𝔼 6)))
        = ∑ i ∈ Finset.range N,
          ((2 * (i : ℝ) + 6) * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i) fun ξ => w ξ), ψ i⟫
            - (2 * (i : ℝ) + 1)
              * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i + 2) fun ξ => w ξ), ψ i⟫)) :
    (∫ ξ, (⟪(ξ : 𝔼 6), c⟫ : ℝ) * gradInner (homExt fun x => (⟪x, d⟫ : ℝ)) (homExt y) ξ
        ∂(sphereMeasure (𝔼 6))) = 0 := by
  rw [hpair (fun ξ => (⟪ξ, c⟫ : ℝ)) d (contDiffOn_homExt_inner_left c)]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [harmonicProj_inner_linear c (by omega : 2 * i ≠ 1),
    harmonicProj_inner_linear c (by omega : 2 * i + 2 ≠ 1), map_zero, inner_zero_left, mul_zero,
    sub_self]

end HarmonicMap
