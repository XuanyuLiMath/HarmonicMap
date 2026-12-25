module

public import HarmonicMap.SixSphere.CurrentBrackets
public import HarmonicMap.Defs.CurrentStep

/-!
# The pairing of one component of the current with a test gradient

`main.tex` lines 3186–3194. The component `(α, β)` of the current pairs with the gradient of a test
function as the projections of `u_{2i} ∧ V` and `u_{2i+2} ∧ V` onto the degree `2 i + 1`, with the
coefficients `2 i + 6` and `-(2 i + 1)`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- The part `v ∧ dv` pairs to zero, as `v` is linear. -/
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

/-- The part `(u - v) ∧ dv` pairs to the antisymmetrized tensor-step sum. -/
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

/-- `∫ (A - B - c·C) = ∫A - ∫B - c·∫C` with opaque integrands. -/
private theorem integral_sub_sub_smul {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {A B C : X → ℝ} (hA : Integrable A ν) (hB : Integrable B ν) (hC : Integrable C ν) (c : ℝ) :
    (∫ ξ, (A ξ - B ξ - c * C ξ) ∂ν)
      = (∫ ξ, A ξ ∂ν) - (∫ ξ, B ξ ∂ν) - c * ∫ ξ, C ξ ∂ν := by
  have h1 : (∫ ξ, (A ξ - B ξ - c * C ξ) ∂ν) = (∫ ξ, (A ξ - B ξ) ∂ν) - ∫ ξ, c * C ξ ∂ν :=
    integral_sub (hA.sub hB) (hC.const_mul c)
  have h2 : (∫ ξ, (A ξ - B ξ) ∂ν) = (∫ ξ, A ξ ∂ν) - ∫ ξ, B ξ ∂ν := integral_sub hA hB
  rw [h1, h2, integral_const_mul]

/-- The antisymmetrized tensor-step pairing is `√2` times the wedge-step pairing. -/
theorem tensorStep_sub_inner_eq_wedge {k : ℕ} (m : ℕ) (V : (𝔼 6) →L[ℝ] 𝔼 k)
    (G : Fin (k + 1) → 𝓛 6) (α β : Fin (k + 1)) (ψ : 𝓛 6) :
    (⟪tensorStep m V G β α, ψ⟫ : ℝ) - ⟪tensorStep m V G α β, ψ⟫
      = √2 * ⟪wedgeStep m V G (α, β), ψ⟫ := by
  rw [wedgeStep, real_inner_smul_left, inner_sub_left, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)), one_mul]

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- The pairing of the current one-form's `(α, β)` component with the test gradient. -/
theorem integral_component_pairing (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hs : 0 < firstHarmonicMass u)
    (α β : Fin (k + 1)) {N : ℕ} {ψ : ℕ → 𝓛 6} {y : (𝔼 6) → ℝ}
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) (hpair : TestPairing N ψ y) :
    (∫ ξ, (∑ i, (bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
          - bivector (firstHarmonic u ξ)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
          - (5 / 2 : ℝ) • bivector (u ξ - firstHarmonic u ξ)
            (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)) (α, β)
        * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) ∂(sphereMeasure (𝔼 6)))
      = -(5 / 2) * √(firstHarmonicMass u) * ∑ i ∈ Finset.range N,
          ⟪(2 * (i : ℝ) + 6)
              • wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) (α, β)
            - (2 * (i : ℝ) + 1)
              • wedgeStep (2 * i + 1) (normalizedHarmonic u)
                (componentClass (2 * i + 2) u) (α, β), ψ i⟫ := by
  have huc : ContDiffOn ℝ ∞ (homExt fun x : 𝔼 6 => firstHarmonic u x) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (firstHarmonic u).contDiff.contDiffOn
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cA : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => firstHarmonic u ξ :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  -- integrability of the three brackets
  have iX := integrable_bivector_dsum (a := u) cu hu.contDiffOn α β hy
  have iY := integrable_bivector_dsum (a := fun x => firstHarmonic u x) cA huc α β hy
  have iZ := integrable_bivector_dsum (a := fun x => u x - firstHarmonic u x)
    (cu.sub cA) huc α β hy
  -- pointwise split of the integrand
  have hsplit : ∀ ξ : sphere (0 : 𝔼 6) 1,
      (∑ i, (bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ)
            - bivector (firstHarmonic u ξ)
              (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)
            - (5 / 2 : ℝ) • bivector (u ξ - firstHarmonic u ξ)
              (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ)) (α, β)
          * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1))
        = (∑ i, bivector (u ξ) (conformalField u (EuclideanSpace.single i 1) ξ) (α, β)
            * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1))
          - (∑ i, bivector (firstHarmonic u ξ)
              (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ) (α, β)
              * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1))
          - (5 / 2 : ℝ) * ∑ i, bivector (u ξ - firstHarmonic u ξ)
              (conformalField (fun η => firstHarmonic u η) (EuclideanSpace.single i 1) ξ) (α, β)
              * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1) := fun ξ => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
    integral_sub_sub_smul iX iY iZ (5 / 2),
    integral_bivector_du_zero u hu hharm hy α β,
    integral_firstHarmonic_bracket_zero u α β hy hpair,
    integral_evenPart_bracket u hu hs α β hy hpair, sub_zero, zero_sub]
  -- the wedge-step algebra
  have h2 : √2 * (√2)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hcore : (√2)⁻¹ * (√(firstHarmonicMass u) * ∑ i ∈ Finset.range N,
        ((2 * (i : ℝ) + 6)
            * ⟪tensorStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) β α, ψ i⟫
          - (2 * (i : ℝ) + 1)
            * ⟪tensorStep (2 * i + 1) (normalizedHarmonic u)
                (componentClass (2 * i + 2) u) β α, ψ i⟫)
      - √(firstHarmonicMass u) * ∑ i ∈ Finset.range N,
        ((2 * (i : ℝ) + 6)
            * ⟪tensorStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) α β, ψ i⟫
          - (2 * (i : ℝ) + 1)
            * ⟪tensorStep (2 * i + 1) (normalizedHarmonic u)
                (componentClass (2 * i + 2) u) α β, ψ i⟫))
      = √(firstHarmonicMass u) * ∑ i ∈ Finset.range N,
          ⟪(2 * (i : ℝ) + 6)
              • wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) (α, β)
            - (2 * (i : ℝ) + 1)
              • wedgeStep (2 * i + 1) (normalizedHarmonic u)
                (componentClass (2 * i + 2) u) (α, β), ψ i⟫ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have r0 := tensorStep_sub_inner_eq_wedge (2 * i + 1) (normalizedHarmonic u)
      (componentClass (2 * i) u) α β (ψ i)
    have r2 := tensorStep_sub_inner_eq_wedge (2 * i + 1) (normalizedHarmonic u)
      (componentClass (2 * i + 2) u) α β (ψ i)
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    linear_combination
      ((2 * (i : ℝ) + 6)
          * ⟪wedgeStep (2 * i + 1) (normalizedHarmonic u) (componentClass (2 * i) u) (α, β), ψ i⟫
        - (2 * (i : ℝ) + 1)
          * ⟪wedgeStep (2 * i + 1) (normalizedHarmonic u)
              (componentClass (2 * i + 2) u) (α, β), ψ i⟫) * h2
        + (√2)⁻¹ * (2 * (i : ℝ) + 6) * r0 - (√2)⁻¹ * (2 * (i : ℝ) + 1) * r2
  rw [hcore]; ring

end HarmonicMap
