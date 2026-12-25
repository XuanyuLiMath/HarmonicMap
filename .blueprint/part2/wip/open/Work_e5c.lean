module

public import P2.Work_e5b
public import P2.TensorLink

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- The adjoint of the unnormalized first harmonic is `√s` times that of the normalized one. -/
theorem firstHarmonic_adjoint_smul (hs : 0 < firstHarmonicMass u) (β : Fin (k + 1)) :
    (firstHarmonic u).adjoint (EuclideanSpace.single β 1)
      = √(firstHarmonicMass u)
        • (normalizedHarmonic u).adjoint (EuclideanSpace.single β 1) := by
  refine ext_inner_left ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, firstHarmonic_eq_smul u hs, smul_apply,
    real_inner_smul_right, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_right]

/-- The directional step in the adjoint-of-first-harmonic direction rescales by `√s`. -/
theorem dirStep_firstHarmonic_adjoint (hs : 0 < firstHarmonicMass u) (m : ℕ) (β : Fin (k + 1))
    (φ : 𝓛 6) :
    dirStep 6 m ((firstHarmonic u).adjoint (EuclideanSpace.single β 1)) φ
      = √(firstHarmonicMass u)
        • dirStep 6 m ((normalizedHarmonic u).adjoint (EuclideanSpace.single β 1)) φ := by
  rw [firstHarmonic_adjoint_smul u hs β, dirStep, dirStep, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, sphereMul_smul, map_smul]

/-- **The `u ∧ du` bracket of E5 integrates to zero** (co-closedness of `u ∧ du`). -/
theorem integral_bivector_du_zero (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {y : (𝔼 6) → ℝ}
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) (α β : Fin (k + 1)) :
    (∫ ξ, (∑ i, bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ) (α, β)
        * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) ∂(sphereMeasure (𝔼 6))) = 0 := by
  have hU := hu.contDiffOn
  have hconst : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 6 => (EuclideanSpace.single α 1 : 𝔼 k)) {0}ᶜ :=
    contDiffOn_const
  have hsmul : ContDiffOn ℝ ∞ (homExt fun x => y x • (EuclideanSpace.single β 1 : 𝔼 k)) {0}ᶜ :=
    hy.smul contDiffOn_const
  -- pointwise: the bracket is `(√2)⁻¹` times a wedge pairing
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (∑ i, bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ) (α, β)
          * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1))
        = (√2)⁻¹ * wedgePairing u (fun _ => (EuclideanSpace.single α 1 : 𝔼 k))
            (fun x => y x • (EuclideanSpace.single β 1 : 𝔼 k)) ξ := fun ξ => by
    rw [wedgePairing, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [conformalField_smul_const hy _ i ξ.2, bivector_apply]
    simp only [real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    integral_wedgePairing_comm hu hharm hconst hsmul]
  -- the swapped pairing has a constant second field, hence vanishes
  have hzero : ∀ ξ : sphere (0 : 𝔼 6) 1,
      wedgePairing u (fun x => y x • (EuclideanSpace.single β 1 : 𝔼 k))
          (fun _ => (EuclideanSpace.single α 1 : 𝔼 k)) ξ = 0 := fun ξ => by
    rw [wedgePairing]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [conformalField_const]
    simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hzero), integral_zero, mul_zero]

end HarmonicMap
