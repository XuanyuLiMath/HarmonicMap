module

public import HarmonicMap.Sphere.OddTestFunction
public import HarmonicMap.Sphere.TensorStep
public import HarmonicMap.Link.Array
public import HarmonicMap.Calculus.Bivector
public import HarmonicMap.Link.ColumnForms
public import HarmonicMap.SixSphere.TensorLink
public import HarmonicMap.Sphere.ProjectionParity

/-!
# The parts of the current paired with a test gradient

`main.tex` lines 3186–3194. For the one-form `u ∧ du - v ∧ dv - (5/2) (u - v) ∧ dv` the part `u ∧
du` is co-closed, and the parts with `dv` reduce to pairings of the coordinates of `u` and `v` with
the gradients of linear functions.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- `L²(S^n)`. -/
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

/-- The Dirichlet pairing as a sum over the coordinate directions. -/
theorem gradInner_eq_sum_single {d : ℕ} (f g : (𝔼 d) → ℝ) (ξ : 𝔼 d) :
    gradInner f g ξ = ∑ i, fderiv ℝ f ξ (EuclideanSpace.single i 1)
        * fderiv ℝ g ξ (EuclideanSpace.single i 1) := by
  rw [gradInner,
    sum_inner_apply_orthonormalBasis (stdOrthonormalBasis ℝ (𝔼 d))
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (fderiv ℝ f ξ) (fderiv ℝ g ξ)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [EuclideanSpace.basisFun_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The `β`-coordinate of the conformal field of a linear map is the conformal field of its
`β`-coordinate linear form. -/
theorem conformalField_coord {k : ℕ} (A : (𝔼 6) →L[ℝ] 𝔼 k) (i : Fin 7) (β : Fin (k + 1))
    {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    conformalField (fun ζ => A ζ) (EuclideanSpace.single i 1) ξ β
      = fderiv ℝ (homExt fun x => (⟪x, A.adjoint (EuclideanSpace.single β 1)⟫ : ℝ)) ξ
          (EuclideanSpace.single i 1) := by
  have he : (fun x : 𝔼 6 => (⟪x, A.adjoint (EuclideanSpace.single β 1)⟫ : ℝ))
      = fun x => (innerSL ℝ (A.adjoint (EuclideanSpace.single β 1))) x := by
    funext x; rw [innerSL_apply_apply]
    exact real_inner_comm (A.adjoint (EuclideanSpace.single β 1)) x
  rw [he]
  change conformalField (fun ζ => A ζ) (EuclideanSpace.single i 1) ξ β
    = conformalField (fun x => (innerSL ℝ (A.adjoint (EuclideanSpace.single β 1))) x)
        (EuclideanSpace.single i 1) ξ
  rw [conformalField_clm A _ hξ,
    conformalField_clm (innerSL ℝ (A.adjoint (EuclideanSpace.single β 1))) _ hξ]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, innerSL_apply_apply,
    clm_apply_eq_inner_adjoint, EuclideanSpace.inner_single_right,
    real_inner_comm (A.adjoint (EuclideanSpace.single β 1))]

/-- The conformal field of `y • c` for a constant target vector `c`. -/
theorem conformalField_smul_const {k : ℕ} {y : (𝔼 6) → ℝ}
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) (c : 𝔼 k) (i : Fin 7) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    conformalField (fun x => y x • c) (EuclideanSpace.single i 1) ξ
      = (fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) • c := by
  have h : HasFDerivAt (homExt fun x => y x • c) ((fderiv ℝ (homExt y) ξ).smulRight c) ξ :=
    (hasFDerivAt_homExt_sphere hy hξ).smul_const c
  rw [conformalField, h.fderiv, ContinuousLinearMap.smulRight_apply]

/-- The conformal field of a constant map vanishes. -/
theorem conformalField_const {k : ℕ} (c : 𝔼 k) (a : 𝔼 6) (ξ : 𝔼 6) :
    conformalField (fun _ => c) a ξ = 0 := by
  rw [conformalField, show (homExt fun _ : 𝔼 6 => c) = fun _ => c from rfl]
  simp

/-- The coordinate sum of a linear map's conformal field
against a test gradient is the Dirichlet pairing with the corresponding coordinate form. -/
theorem sum_conformalField_coord_mul {k : ℕ} (A : (𝔼 6) →L[ℝ] 𝔼 k) (β : Fin (k + 1))
    (y : (𝔼 6) → ℝ) {ξ : 𝔼 6} (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    (∑ i, (conformalField (fun ζ => A ζ) (EuclideanSpace.single i 1) ξ β)
        * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1))
      = gradInner (homExt fun x => (⟪x, A.adjoint (EuclideanSpace.single β 1)⟫ : ℝ))
          (homExt y) ξ := by
  rw [gradInner_eq_sum_single]
  exact Finset.sum_congr rfl fun i _ => by rw [conformalField_coord A i β hξ]

section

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

/-- The one-form `u ∧ du` is co-closed: its pairing with every gradient vanishes. -/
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

end

section

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- Pairing the coordinate `u_α` with the gradient of the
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

/-- A linear coordinate has no even-degree part, so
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

end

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

/-- The pairing of a target field with the differential of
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

/-- A coordinate of the exterior product is continuous in its arguments. -/
theorem continuous_bivector_coord {k : ℕ} {X : Type*} [TopologicalSpace X] {a b : X → 𝔼 k}
    (ha : Continuous a) (hb : Continuous b) (p : Fin (k + 1) × Fin (k + 1)) :
    Continuous fun ξ => bivector (a ξ) (b ξ) p := by
  have he : (fun ξ => bivector (a ξ) (b ξ) p)
      = fun ξ => (a ξ p.1 * b ξ p.2 - a ξ p.2 * b ξ p.1) / √2 := by
    funext ξ; rw [bivector_apply]
  rw [he]
  have h1 : Continuous fun ξ => a ξ p.1 := (EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.comp ha
  have h2 : Continuous fun ξ => a ξ p.2 := (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.comp ha
  have h3 : Continuous fun ξ => b ξ p.1 := (EuclideanSpace.proj (𝕜 := ℝ) p.1).continuous.comp hb
  have h4 : Continuous fun ξ => b ξ p.2 := (EuclideanSpace.proj (𝕜 := ℝ) p.2).continuous.comp hb
  exact (((h1.mul h4).sub (h2.mul h3)).div_const _)

/-- Continuity of the field `ξ ↦ conformalField g e ξ` on the sphere. -/
theorem continuous_conformalField_sphere {k : ℕ} {g : (𝔼 6) → 𝔼 k}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (e : 𝔼 6) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 => conformalField (fun ζ => g ζ) e ξ :=
  (contDiffOn_conformalField hg e).continuousOn.comp_continuous continuous_subtype_val
    fun ξ => ne_zero_of_mem_unit_sphere ξ

/-- Continuity of a coordinate of a test gradient on the sphere. -/
theorem continuous_fderiv_homExt_single {y : (𝔼 6) → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (i : Fin 7) :
    Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      fderiv ℝ (homExt y) (ξ : 𝔼 6) (EuclideanSpace.single i 1) :=
  ((hy.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
      (by exact_mod_cast le_top)).clm_apply continuousOn_const).comp_continuous
    continuous_subtype_val fun ξ => ne_zero_of_mem_unit_sphere ξ

/-- Integrability of a coordinate of `a ∧ dg` paired with a test gradient. -/
theorem integrable_bivector_dsum {k : ℕ} {a : (𝔼 6) → 𝔼 k}
    (ha : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => a ξ) {g : (𝔼 6) → 𝔼 k}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (α β : Fin (k + 1)) {y : (𝔼 6) → ℝ}
    (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
      ∑ i, bivector (a ξ) (conformalField (fun ζ => g ζ) (EuclideanSpace.single i 1) ξ) (α, β)
        * fderiv ℝ (homExt y) ξ (EuclideanSpace.single i 1)) (sphereMeasure (𝔼 6)) :=
  integrable_sphere_of_continuous 6 _ (continuous_finsetSum _ fun i _ =>
    (continuous_bivector_coord ha (continuous_conformalField_sphere hg _) (α, β)).mul
      (continuous_fderiv_homExt_single hy i))

end HarmonicMap
