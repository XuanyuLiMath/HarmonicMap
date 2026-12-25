module

public import P2.Work_e5f

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The Dirichlet pairing property of the test field (the third conjunct of E3). -/
abbrev TestPairing (N : ℕ) (ψ : ℕ → 𝓛 6) (y : (𝔼 6) → ℝ) : Prop :=
  ∀ (w : (𝔼 6) → ℝ) (a : 𝔼 6), ContDiffOn ℝ ∞ (homExt w) {0}ᶜ →
    (∫ ξ, w ξ * gradInner (homExt fun x => (⟪x, a⟫ : ℝ)) (homExt y) ξ ∂(sphereMeasure (𝔼 6)))
      = ∑ i ∈ Finset.range N,
        ((2 * (i : ℝ) + 6) * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i) fun ξ => w ξ), ψ i⟫
          - (2 * (i : ℝ) + 1)
            * ⟪dirStep 6 (2 * i + 1) a (harmonicProj 6 (2 * i + 2) fun ξ => w ξ), ψ i⟫)

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- **The `v ∧ dv` bracket of E5 integrates to zero** (`A ξ` is a linear field). -/
theorem integral_firstHarmonic_bracket_zero (α β : Fin (k + 1)) {N : ℕ} {ψ : ℕ → 𝓛 6}
    {y : (𝔼 6) → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) (hpair : TestPairing N ψ y) :
    (∫ ξ, (∑ i, bivector (firstHarmonic u ξ) (conformalField (fun η => firstHarmonic u η)
        (EuclideanSpace.single i 1) ξ) (α, β)
      * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) ∂(sphereMeasure (𝔼 6))) = 0 := by
  have hcont : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u ξ :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  rw [integral_bivector_dv_bracket u hcont α β hy]
  have hz : ∀ γ δ : Fin (k + 1),
      (∫ ξ, firstHarmonic u ξ γ * gradInner
        (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single δ 1)⟫ : ℝ))
        (homExt y) ξ ∂(sphereMeasure (𝔼 6))) = 0 := fun γ δ => by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      rw [clm_apply_eq_inner_adjoint])]
    exact integral_linear_coord_pairing_zero ((firstHarmonic u).adjoint (EuclideanSpace.single γ 1))
      ((firstHarmonic u).adjoint (EuclideanSpace.single δ 1)) hpair
  rw [hz α β, hz β α, sub_zero, mul_zero]

/-- **The `(u − v) ∧ dv` bracket of E5** is the antisymmetrized tensor-step sum. -/
theorem integral_evenPart_bracket (hu : IsSmoothLink 6 k u) (hs : 0 < firstHarmonicMass u)
    (α β : Fin (k + 1)) {N : ℕ} {ψ : ℕ → 𝓛 6} {y : (𝔼 6) → ℝ}
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) (hpair : TestPairing N ψ y) :
    (∫ ξ, (∑ i, bivector (u ξ - firstHarmonic u ξ) (conformalField (fun η => firstHarmonic u η)
        (EuclideanSpace.single i 1) ξ) (α, β)
      * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) ∂(sphereMeasure (𝔼 6)))
      = (√2)⁻¹ * (√(firstHarmonicMass u) * ∑ i ∈ Finset.range N,
            ((2 * (i : ℝ) + 6)
                * ⟪tensorStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) β α,
                    ψ i⟫
              - (2 * (i : ℝ) + 1)
                * ⟪tensorStep (2 * i + 1) (normalizedHarmonic u)
                    (componentClass (2 * i + 2) u) β α, ψ i⟫)
          - √(firstHarmonicMass u) * ∑ i ∈ Finset.range N,
            ((2 * (i : ℝ) + 6)
                * ⟪tensorStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) α β,
                    ψ i⟫
              - (2 * (i : ℝ) + 1)
                * ⟪tensorStep (2 * i + 1) (normalizedHarmonic u)
                    (componentClass (2 * i + 2) u) α β, ψ i⟫)) := by
  have hcont : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (fun x => u x - firstHarmonic u x) ξ :=
    (continuous_sphere_restrict hu.contDiffOn.continuousOn).sub
      ((firstHarmonic u).continuous.comp continuous_subtype_val)
  rw [integral_bivector_dv_bracket u (a := fun x => u x - firstHarmonic u x) hcont α β hy]
  simp only []
  have hsub : ∀ γ δ : Fin (k + 1),
      (∫ ξ, (u ξ - firstHarmonic u ξ) γ * gradInner
          (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single δ 1)⟫ : ℝ))
          (homExt y) ξ ∂(sphereMeasure (𝔼 6)))
        = (∫ ξ, u ξ γ * gradInner
            (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single δ 1)⟫ : ℝ))
            (homExt y) ξ ∂(sphereMeasure (𝔼 6)))
          - ∫ ξ, (⟪(ξ : 𝔼 6), (firstHarmonic u).adjoint (EuclideanSpace.single γ 1)⟫ : ℝ)
            * gradInner
              (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single δ 1)⟫ : ℝ))
              (homExt y) ξ ∂(sphereMeasure (𝔼 6)) := fun γ δ => by
    have iu : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => u ξ γ * gradInner
        (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single δ 1)⟫ : ℝ))
        (homExt y) ξ) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _
        ((continuous_sphere_restrict (contDiffOn_homExt_coord hu γ).continuousOn).mul
          (continuous_gradInner_inner_left hy _))
    have iL : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), (firstHarmonic u).adjoint (EuclideanSpace.single γ 1)⟫ : ℝ) * gradInner
          (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single δ 1)⟫ : ℝ))
          (homExt y) ξ) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _
        ((continuous_subtype_val.inner continuous_const).mul
          (continuous_gradInner_inner_left hy _))
    have hpt : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (u ξ - firstHarmonic u ξ) γ * gradInner
            (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single δ 1)⟫ : ℝ))
            (homExt y) ξ
          = u ξ γ * gradInner
              (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single δ 1)⟫ : ℝ))
              (homExt y) ξ
            - (⟪(ξ : 𝔼 6), (firstHarmonic u).adjoint (EuclideanSpace.single γ 1)⟫ : ℝ)
              * gradInner
                (homExt fun x => (⟪x, (firstHarmonic u).adjoint (EuclideanSpace.single δ 1)⟫ : ℝ))
                (homExt y) ξ := fun ξ => by
      rw [PiLp.sub_apply, clm_apply_eq_inner_adjoint]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub iu iL]
  rw [hsub α β, hsub β α,
    integral_u_coord_pairing u hu hs α β hpair, integral_u_coord_pairing u hu hs β α hpair,
    integral_linear_coord_pairing_zero ((firstHarmonic u).adjoint (EuclideanSpace.single α 1))
      ((firstHarmonic u).adjoint (EuclideanSpace.single β 1)) hpair,
    integral_linear_coord_pairing_zero ((firstHarmonic u).adjoint (EuclideanSpace.single β 1))
      ((firstHarmonic u).adjoint (EuclideanSpace.single α 1)) hpair, sub_zero, sub_zero]

end HarmonicMap
