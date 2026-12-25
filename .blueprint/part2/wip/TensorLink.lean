module

public import P2.TensorStep
public import HarmonicMap.Defs.SixSphereExterior
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Sphere.Parseval

/-!
# Link quantities as tensor-step quantities (Groups T7, T8)

`main.tex` II.B.3. The chapter's masses of a link `u : S⁶ → S^k` are identified with the array
quantities of the previous file for `V = normalizedHarmonic u` and the degree-`j` harmonic
components `componentClass j u`: the degree mass, the raised and lowered contraction masses, the
lowered exterior mass (T7), the transpose mass in any orthonormal frame of the source (T7), and the
weighted mass and weighted pair (T8).
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

variable {k : ℕ} (u : (𝔼 6) → 𝔼 k)

/-- `(fun ξ => (u_j)_α ξ)` represents the class `componentClass j u α`. -/
theorem componentClass_rfl (j : ℕ) (α : Fin (k + 1)) :
    (fun ξ : sphere (0 : 𝔼 6) 1 => harmonicPart u j ξ α)
      =ᵐ[sphereMeasure (𝔼 6)] componentClass j u α := Filter.EventuallyEq.rfl

/-- **T7.** `n_j = ∑_α ‖(u_j)_α‖²`. -/
theorem degreeMass_eq (j : ℕ) : degreeMass u j = ∑ α, ‖componentClass j u α‖ ^ 2 := by
  rw [degreeMass]
  exact Finset.sum_congr rfl fun α _ => harmonicComponentSq_eq_normSq 6 j (fun ξ => u ξ α)

/-- **T7.** `‖d_j^+‖² = ‖Π_{j+1}(V · u_j)‖²` is the array contraction. -/
theorem raisedMass_eq (j : ℕ) :
    raisedMass u j = ‖contractStep (j + 1) (normalizedHarmonic u) (componentClass j u)‖ ^ 2 := by
  rw [raisedMass, harmonicProj_contract (j + 1) (normalizedHarmonic u)
    (g := fun ξ => harmonicPart u j ξ) (G := componentClass j u)
    (fun α => componentClass_rfl u j α)]

/-- **T7.** `‖d_{l+1}^-‖² = ‖Π_l(V · u_{l+1})‖²` is the array contraction. -/
theorem loweredMass_eq (l : ℕ) :
    loweredMass u (l + 1)
      = ‖contractStep l (normalizedHarmonic u) (componentClass (l + 1) u)‖ ^ 2 := by
  change ‖harmonicProj 6 l (fun ξ => ⟪normalizedHarmonic u ξ, harmonicPart u (l + 1) ξ⟫)‖ ^ 2
      = ‖contractStep l (normalizedHarmonic u) (componentClass (l + 1) u)‖ ^ 2
  rw [harmonicProj_contract l (normalizedHarmonic u)
    (g := fun ξ => harmonicPart u (l + 1) ξ) (G := componentClass (l + 1) u)
    (fun α => componentClass_rfl u (l + 1) α)]

/-- **T7.** `W_2^- = ‖Π_1(u_2 ∧ V)‖²` is the array wedge at degree one. -/
theorem loweredWedgeMass_eq : loweredWedgeMass u = loweredWedge u 2 := by
  change (∑ α, ‖harmonicProj 6 1
      (fun ξ => bivector (harmonicPart u 2 ξ) (normalizedHarmonic u ξ) α)‖ ^ 2)
      = ∑ p, ‖wedgeStep 1 (normalizedHarmonic u) (componentClass 2 u) p‖ ^ 2
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [harmonicProj_bivector 1 (normalizedHarmonic u)
    (g := fun ξ => harmonicPart u 2 ξ) (G := componentClass 2 u)
    (fun β => componentClass_rfl u 2 β) α]

/-- `∫ |V|² = 1`, the normalization of `V = A / √s`. -/
theorem integral_normSq_normalizedHarmonic (hs : 0 < firstHarmonicMass u) :
    ∫ ξ, ‖normalizedHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) = 1 := by
  have hV : ∀ ξ : sphere (0 : 𝔼 6) 1, (‖normalizedHarmonic u ξ‖ ^ 2 : ℝ)
      = (firstHarmonicMass u)⁻¹ * ‖firstHarmonic u ξ‖ ^ 2 := fun ξ => by
    rw [normalizedHarmonic, smul_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
      Real.sq_sqrt hs.le]
  rw [integral_congr_ae (Filter.Eventually.of_forall hV), integral_const_mul]
  exact inv_mul_cancel₀ hs.ne'

/-- **T7.** `∑_β ‖Vᵗ ε_β‖² = 7`. -/
theorem sum_normSq_adjoint_eq_seven (hs : 0 < firstHarmonicMass u) :
    ∑ β, ‖(normalizedHarmonic u).adjoint (EuclideanSpace.single β 1)‖ ^ 2 = 7 := by
  have h := sum_normSq_adjoint_eq_sphere_integral (normalizedHarmonic u)
    (EuclideanSpace.basisFun (Fin (k + 1)) ℝ)
  simp only [EuclideanSpace.basisFun_apply] at h
  rw [h, integral_normSq_normalizedHarmonic u hs]
  norm_num

/-- `A = √s • V`, the unnormalized first harmonic. -/
theorem firstHarmonic_eq_smul (hs : 0 < firstHarmonicMass u) :
    firstHarmonic u = √(firstHarmonicMass u) • normalizedHarmonic u := by
  rw [normalizedHarmonic, smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hs), one_smul]

/-- **T7.** `U'_j = ∑_a ‖∑_α (V (b a))_α (u_j)_α‖²` for any orthonormal frame `b` of the source. -/
theorem transposeMass_eq (hs : 0 < firstHarmonicMass u) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (𝔼 6)) (j : ℕ) :
    transposeMass u j
      = ∑ a, ‖∑ α, (normalizedHarmonic u (b a)) α • componentClass j u α‖ ^ 2 := by
  set V := normalizedHarmonic u with hVdef
  have hrepr : ∀ a, (⇑(∑ α, (V (b a)) α • componentClass j u α) : sphere (0 : 𝔼 6) 1 → ℝ)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪harmonicPart u j ξ, V (b a)⟫ := fun a => by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun α => (V (b a)) α • componentClass j u α,
      (ae_all_iff.mpr fun α => Lp.coeFn_smul ((V (b a)) α) (componentClass j u α) :
        ∀ᵐ ξ ∂(sphereMeasure (𝔼 6)), ∀ α,
          ((V (b a)) α • componentClass j u α) ξ = (V (b a)) α * componentClass j u α ξ)]
      with ξ h1 h2
    rw [h1, Finset.sum_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [h2 α, RCLike.inner_apply, conj_trivial]
    rfl
  have hnorm : ∀ a, ‖∑ α, (V (b a)) α • componentClass j u α‖ ^ 2
      = ∫ ξ, (⟪harmonicPart u j ξ, V (b a)⟫ : ℝ) ^ 2 ∂(sphereMeasure (𝔼 6)) := fun a => by
    rw [← real_inner_self_eq_norm_sq,
      inner_eq_integral_of_aeeq _ _ (hrepr a) (hrepr a)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      (pow_two (⟪harmonicPart u j ξ, V (b a)⟫ : ℝ)).symm)
  have hint : ∀ a, Integrable
      (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪harmonicPart u j ξ, V (b a)⟫ : ℝ) ^ 2)
      (sphereMeasure (𝔼 6)) := fun a => by
    refine (MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
      (∑ α, (V (b a)) α • componentClass j u α)
      (∑ α, (V (b a)) α • componentClass j u α)).congr ?_
    filter_upwards [hrepr a] with ξ h
    change (⟪(∑ α, (V (b a)) α • componentClass j u α) ξ,
        (∑ α, (V (b a)) α • componentClass j u α) ξ⟫ : ℝ)
      = ⟪harmonicPart u j ξ, V (b a)⟫ ^ 2
    rw [RCLike.inner_apply, conj_trivial, h, sq]
  have hadj : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ‖(firstHarmonic u).adjoint (harmonicPart u j ξ)‖ ^ 2)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ =>
        firstHarmonicMass u * ∑ a, (⟪harmonicPart u j ξ, V (b a)⟫ : ℝ) ^ 2 := by
    refine Filter.Eventually.of_forall fun ξ => ?_
    change ‖(firstHarmonic u).adjoint (harmonicPart u j ξ)‖ ^ 2
      = firstHarmonicMass u * ∑ a, (⟪harmonicPart u j ξ, V (b a)⟫ : ℝ) ^ 2
    rw [← b.sum_sq_inner_left ((firstHarmonic u).adjoint (harmonicPart u j ξ)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, firstHarmonic_eq_smul u hs, smul_apply,
      real_inner_smul_right, mul_pow, Real.sq_sqrt hs.le]
  rw [transposeMass, integral_congr_ae hadj, integral_const_mul,
    integral_finsetSum _ fun a _ => hint a, mul_div_cancel_left₀ _ hs.ne']
  exact Finset.sum_congr rfl fun a _ => (hnorm a).symm

/-! ### T8 : the weighted masses -/

/-- Integrability of a sum of products of two `L²` families. -/
private theorem integrable_sum_mul (G G' : Fin (k + 1) → 𝓛 6) :
    Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ∑ α, G α ξ * G' α ξ) (sphereMeasure (𝔼 6)) :=
  integrable_finsetSum _ fun α _ =>
    (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (G α) (G' α)).congr
      (Filter.Eventually.of_forall fun ξ => by
        change (⟪G α ξ, G' α ξ⟫ : ℝ) = G α ξ * G' α ξ
        rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- **T8.** `M'_j = n_j - ∑_{β α} ‖Vᵗε_β (u_j)_α‖²`. -/
theorem weightedMass_eq (j : ℕ) :
    weightedMass u j
      = degreeMass u j
        - ∑ β, ∑ α, ‖sphereMul 6 ((normalizedHarmonic u).adjoint (EuclideanSpace.single β 1))
            (componentClass j u α)‖ ^ 2 := by
  obtain ⟨hT2a, hT2b, hT2c⟩ :=
    integral_normSq_clm_mul (normalizedHarmonic u) (componentClass j u) (componentClass j u)
  have hpt : (fun ξ : sphere (0 : 𝔼 6) 1 => lengthDefect u ξ * ‖harmonicPart u j ξ‖ ^ 2)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ =>
        (∑ α, componentClass j u α ξ * componentClass j u α ξ)
          - ‖normalizedHarmonic u ξ‖ ^ 2
            * ∑ α, componentClass j u α ξ * componentClass j u α ξ := by
    refine Filter.Eventually.of_forall fun ξ => ?_
    change lengthDefect u ξ * ‖harmonicPart u j ξ‖ ^ 2
        = (∑ α, componentClass j u α ξ * componentClass j u α ξ)
          - ‖normalizedHarmonic u ξ‖ ^ 2 * ∑ α, componentClass j u α ξ * componentClass j u α ξ
    have hnorm : ‖harmonicPart u j ξ‖ ^ 2
        = ∑ α, componentClass j u α ξ * componentClass j u α ξ := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun α _ => ?_
      change ‖componentClass j u α ξ‖ ^ 2 = componentClass j u α ξ * componentClass j u α ξ
      rw [Real.norm_eq_abs, sq_abs, pow_two]
    rw [hnorm]
    change (1 - ‖normalizedHarmonic u ξ‖ ^ 2)
        * (∑ α, componentClass j u α ξ * componentClass j u α ξ)
      = (∑ α, componentClass j u α ξ * componentClass j u α ξ)
        - ‖normalizedHarmonic u ξ‖ ^ 2 * ∑ α, componentClass j u α ξ * componentClass j u α ξ
    ring
  rw [weightedMass, integral_congr_ae hpt, integral_sub (integrable_sum_mul (componentClass j u)
    (componentClass j u)) hT2b, hT2c, hT2a, degreeMass_eq]
  simp only [real_inner_self_eq_norm_sq]

/-- **T8.** `N'_j = -(∑_p ⟪W_j^+, W_{j+2}^+⟫ + ⟪d_j^+, d_{j+2}^+⟫)`. -/
theorem weightedPair_eq (j : ℕ) :
    weightedPair u j
      = -((∑ p, ⟪wedgeStep (j + 1) (normalizedHarmonic u) (componentClass j u) p,
              wedgeStep (j + 1) (normalizedHarmonic u) (componentClass (j + 2) u) p⟫)
        + ⟪contractStep (j + 1) (normalizedHarmonic u) (componentClass j u),
            contractStep (j + 1) (normalizedHarmonic u) (componentClass (j + 2) u)⟫) := by
  obtain ⟨hT2a, hT2b, hT2c⟩ :=
    integral_normSq_clm_mul (normalizedHarmonic u) (componentClass j u) (componentClass (j + 2) u)
  have hmem : ∀ α, componentClass j u α ∈ sphericalHarmonic 6 j := fun α => harmonicProj_mem 6 j _
  have hmem2 : ∀ α, componentClass (j + 2) u α ∈ sphericalHarmonic 6 (j + 2) :=
    fun α => harmonicProj_mem 6 (j + 2) _
  have hzero : (∫ ξ, ∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ
      ∂(sphereMeasure (𝔼 6))) = 0 := by
    rw [hT2c]
    exact Finset.sum_eq_zero fun α _ =>
      sphericalHarmonic_orthogonalFamily 6 (by omega : j ≠ j + 2) ⟨_, hmem α⟩ ⟨_, hmem2 α⟩
  have hBridge : (∑ β, ∑ α,
      ⟪sphereMul 6 ((normalizedHarmonic u).adjoint (EuclideanSpace.single β 1))
          (componentClass j u α),
        sphereMul 6 ((normalizedHarmonic u).adjoint (EuclideanSpace.single β 1))
          (componentClass (j + 2) u α)⟫)
      = ∑ β, ∑ α, ⟪tensorStep (j + 1) (normalizedHarmonic u) (componentClass j u) β α,
          tensorStep (j + 1) (normalizedHarmonic u) (componentClass (j + 2) u) β α⟫ :=
    Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ =>
      (inner_dirStep_cross ((normalizedHarmonic u).adjoint (EuclideanSpace.single β 1))
        ((normalizedHarmonic u).adjoint (EuclideanSpace.single β 1)) (hmem α) (hmem2 α)).symm
  have hpt : (fun ξ : sphere (0 : 𝔼 6) 1 =>
        lengthDefect u ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ =>
        (∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ)
          - ‖normalizedHarmonic u ξ‖ ^ 2
            * ∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ := by
    refine Filter.Eventually.of_forall fun ξ => ?_
    change lengthDefect u ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫
        = (∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ)
          - ‖normalizedHarmonic u ξ‖ ^ 2
            * ∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ
    have hinner : (⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ : ℝ)
        = ∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [RCLike.inner_apply, conj_trivial]
      exact mul_comm _ _
    rw [hinner]
    change (1 - ‖normalizedHarmonic u ξ‖ ^ 2)
        * (∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ)
      = (∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ)
        - ‖normalizedHarmonic u ξ‖ ^ 2
          * ∑ α, componentClass j u α ξ * componentClass (j + 2) u α ξ
    ring
  rw [weightedPair, integral_congr_ae hpt,
    integral_sub (integrable_sum_mul (componentClass j u) (componentClass (j + 2) u)) hT2b,
    hzero, hT2a, hBridge, tensorStep_cross j (normalizedHarmonic u) hmem hmem2, zero_sub]

end HarmonicMap
