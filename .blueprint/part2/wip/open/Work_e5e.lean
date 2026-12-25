module

public import P2.Work_e5d

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The Dirichlet pairing of a linear coordinate with the test field is continuous on the
sphere. -/
theorem continuous_gradInner_inner_left {y : (𝔼 6) → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (d : 𝔼 6) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradInner (homExt fun x => (⟪x, d⟫ : ℝ)) (homExt y) ξ :=
  (continuousOn_gradInner (contDiffOn_homExt_inner_left d) hy
      isOpen_compl_singleton).comp_continuous
    continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- **The general `a ∧ dv` bracket of E5.** The pairing of a target field with the differential of
the first harmonic splits into two Dirichlet pairings of its coordinates. -/
theorem integral_bivector_dv_bracket {a : (𝔼 6) → 𝔼 k}
    (ha : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => a ξ) (α β : Fin (k + 1))
    {y : (𝔼 6) → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) :
    (∫ ξ, (∑ i, bivector (a ξ) (conformalField (fun ζ => firstHarmonic u ζ)
          (EuclideanSpace.single i 1) ξ) (α, β)
        * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) ∂(sphereMeasure (𝔼 6)))
      = (√2)⁻¹ * ((∫ ξ, a ξ α * gradInner
            (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single β 1)⟫ : ℝ))
            (homExt y) ξ ∂(sphereMeasure (𝔼 6)))
          - ∫ ξ, a ξ β * gradInner
            (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single α 1)⟫ : ℝ))
            (homExt y) ξ ∂(sphereMeasure (𝔼 6))) := by
  have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (∑ i, bivector (a ξ) (conformalField (fun ζ => firstHarmonic u ζ)
            (EuclideanSpace.single i 1) ξ) (α, β)
          * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1))
        = (√2)⁻¹ * (a ξ α * gradInner
              (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single β 1)⟫ : ℝ))
              (homExt y) ξ
            - a ξ β * gradInner
              (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single α 1)⟫ : ℝ))
              (homExt y) ξ) := fun ξ => by
    have hβ := sum_conformalField_coord_mul (firstHarmonic u) β y ξ.2
    have hα := sum_conformalField_coord_mul (firstHarmonic u) α y ξ.2
    rw [← hβ, ← hα, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bivector_apply]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
  have cA : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => a ξ α :=
    (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp ha
  have cB : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => a ξ β :=
    (EuclideanSpace.proj (𝕜 := ℝ) β).continuous.comp ha
  have iα : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => a ξ α * gradInner
      (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single β 1)⟫ : ℝ))
      (homExt y) ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (cA.mul (continuous_gradInner_inner_left hy ((firstHarmonic u).adjoint
        (EuclideanSpace.single β 1))))
  have iβ : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => a ξ β * gradInner
      (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single α 1)⟫ : ℝ))
      (homExt y) ξ) (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _
      (cB.mul (continuous_gradInner_inner_left hy ((firstHarmonic u).adjoint
        (EuclideanSpace.single α 1))))
  rw [integral_sub iα iβ]

end HarmonicMap
