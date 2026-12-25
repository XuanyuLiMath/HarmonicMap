module

public import HarmonicMap.SixSphere.ExteriorTail
public import HarmonicMap.SixSphere.ExteriorDensity

/-!
# The spectral gap for the components of `u ∧ v`

`main.tex` lines 3245–3295. For `g = (u ∧ v)_q` and `g₁ = ((p - ū) ∧ v)_q` the projections of `g₁`
of degree `j ≠ 1` are those of `g` for odd `j` and zero for even `j`. With `λ_j ≥ 24` for `j ≥ 3`
this bounds the mass of `g₁` above degree one by `∫ |∇g|² - 6 ∫ g²`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- **The spectral gap for an odd part.** If `g₁` is the odd part of `g` up to a linear function and
`∫ g = 0`, the mass of `g₁` above degree one is at most `(∫ |∇g|² - 6 ∫ g²) / 18`. -/
theorem odd_part_gap {g : (𝔼 6) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (a : 𝔼 6)
    (h0 : ∫ ξ, g ξ ∂(sphereMeasure (𝔼 6)) = 0) :
    18 * ((∫ ξ, (1 / 2 * (g ξ - g (-ξ)) - 0 - ⟪(ξ : 𝔼 6), a⟫) ^ 2 ∂(sphereMeasure (𝔼 6)))
        - harmonicComponentSq 6 1 (fun ξ => 1 / 2 * (g ξ - g (-ξ)) - 0 - ⟪ξ, a⟫))
      ≤ (∫ ξ, gradNormSq (homExt g) ξ ∂(sphereMeasure (𝔼 6)))
        - 6 * ∫ ξ, g ξ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
  have ho : ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (g ξ - g (-ξ))) {0}ᶜ :=
    contDiffOn_const.mul (hg.sub (contDiffOn_homExt_comp_neg hg))
  have hl : ContDiffOn ℝ ∞ (homExt fun ξ : 𝔼 6 => (⟪ξ, a⟫ : ℝ)) {0}ᶜ := by
    have h := contDiffOn_homExt_clm (innerSL ℝ a)
    refine h.congr fun ξ _ => ?_
    simp only [homExt, innerSL_apply_apply]
    exact real_inner_comm _ _
  have hg₁ : ContDiffOn ℝ ∞ (homExt fun ξ => 1 / 2 * (g ξ - g (-ξ)) - 0 - ⟪ξ, a⟫) {0}ᶜ :=
    (ho.sub contDiffOn_const).sub hl
  have p1 := sphere_l2_parseval 6 _ hg₁
  have p2 := sphere_l2_parseval 6 g hg
  have p3 := sphere_dirichlet_parseval 6 g hg
  simp only [Real.norm_eq_abs, sq_abs] at p1 p2
  -- the projections of degree at least two
  have hk : ∀ j, 2 ≤ j → harmonicComponentSq 6 j (fun ξ => 1 / 2 * (g ξ - g (-ξ)) - 0 - ⟪ξ, a⟫)
      = if Even j then 0 else harmonicComponentSq 6 j g := fun j hj => by
    rw [harmonicComponentSq_sub_const_sub_linear hj ho, harmonicComponentSq_oddPart hg]
  have hz : harmonicComponentSq 6 0 (fun ξ => 1 / 2 * (g ξ - g (-ξ)) - 0 - ⟪ξ, a⟫) = 0 := by
    rw [harmonicComponentSq_zero hg₁, sphere_integral_eq_zero_of_odd (d := 6)
      (f := fun ξ => 1 / 2 * (g ξ - g (-ξ)) - 0 - ⟪ξ, a⟫) fun ξ => by
        rw [neg_neg, inner_neg_left]; ring]
    norm_num
  have hz' : harmonicComponentSq 6 0 g = 0 := by
    rw [harmonicComponentSq_zero hg, h0]; norm_num
  have h1 := (p1.sub (hasSum_ite_eq 1 (harmonicComponentSq 6 1
    fun ξ => 1 / 2 * (g ξ - g (-ξ)) - 0 - ⟪ξ, a⟫))).mul_left 18
  refine hasSum_le (fun j => ?_) h1 (p3.sub (p2.mul_left 6))
  have hc := harmonicComponentSq_nonneg 6 j g
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · rw [hz, hz', ite_eq_right (by norm_num)]; norm_num
    · rw [ite_eq_left rfl]; norm_num [sphericalEigenvalue]
  · have hj1 : j ≠ 1 := by omega
    have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
    rw [hk j hj]
    simp only [hj1, ite_false, sub_zero]
    split_ifs with he
    · have h2 : 6 ≤ sphericalEigenvalue 6 j := by
        rw [sphericalEigenvalue]; push_cast; nlinarith
      have := mul_nonneg (sub_nonneg.mpr h2) hc
      linarith
    · have hj3 : (3 : ℝ) ≤ j := by
        have h3 : j ≠ 2 := fun h => he (h ▸ even_two)
        have h4 : 3 ≤ j := by omega
        exact_mod_cast h4
      have h2 : 24 ≤ sphericalEigenvalue 6 j := by
        rw [sphericalEigenvalue]; push_cast; nlinarith
      have := mul_nonneg (sub_nonneg.mpr h2) hc
      linarith

/-- The degree-0 extension of a component of `u ∧ A ξ` is smooth. -/
theorem contDiffOn_homExt_bivector (hu : IsSmoothLink 6 k u) (A : (𝔼 6) →L[ℝ] 𝔼 k)
    (q : Fin (k + 1) × Fin (k + 1)) :
    ContDiffOn ℝ ∞ (homExt fun η => bivector (u η) (A η) q) {0}ᶜ := by
  have hA := contDiffOn_homExt_clm A
  have h1 : ∀ α, ContDiffOn ℝ ∞ (fun x => homExt u x α) {0}ᶜ := fun α =>
    (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn hu.contDiffOn
  have h2 : ∀ α, ContDiffOn ℝ ∞ (fun x => homExt (fun η => A η) x α) {0}ᶜ := fun α =>
    (EuclideanSpace.proj (𝕜 := ℝ) α).contDiff.comp_contDiffOn hA
  exact (((h1 q.1).mul (h2 q.2)).sub ((h1 q.2).mul (h2 q.1))).div_const (√2)

/-- The derivative of a component of `u ∧ A ξ` on the sphere. -/
theorem fderiv_homExt_bivector (hu : IsSmoothLink 6 k u) (A : (𝔼 6) →L[ℝ] 𝔼 k) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) (v : 𝔼 6) (q : Fin (k + 1) × Fin (k + 1)) :
    fderiv ℝ (homExt fun η => bivector (u η) (A η) q) ξ v
      = (bivector (conformalField u v ξ) (A ξ)
        + bivector (u ξ) (conformalField (fun η => A η) v ξ)) q := by
  have hξ0 : ξ ∈ ({0}ᶜ : Set (𝔼 6)) := ne_of_mem_sphere hξ one_ne_zero
  have hnhds := isOpen_compl_singleton.mem_nhds hξ0
  have du : HasFDerivAt (homExt u) (fderiv ℝ (homExt u) ξ) ξ :=
    ((hu.contDiffOn.contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
  have dA : HasFDerivAt (homExt fun η => A η) (fderiv ℝ (homExt fun η => A η) ξ) ξ :=
    (((contDiffOn_homExt_clm A).contDiffAt hnhds).differentiableAt (by simp)).hasFDerivAt
  have h1 : ∀ α, HasFDerivAt (fun x => homExt u x α)
      ((EuclideanSpace.proj (𝕜 := ℝ) α).comp (fderiv ℝ (homExt u) ξ)) ξ := fun α =>
    (EuclideanSpace.proj (𝕜 := ℝ) α : 𝔼 k →L[ℝ] ℝ).hasFDerivAt.comp ξ du
  have h2 : ∀ α, HasFDerivAt (fun x => homExt (fun η => A η) x α)
      ((EuclideanSpace.proj (𝕜 := ℝ) α).comp (fderiv ℝ (homExt fun η => A η) ξ)) ξ := fun α =>
    (EuclideanSpace.proj (𝕜 := ℝ) α : 𝔼 k →L[ℝ] ℝ).hasFDerivAt.comp ξ dA
  have h3 := (((h1 q.1).fun_mul (h2 q.2)).fun_sub ((h1 q.2).fun_mul (h2 q.1))).mul_const (√2)⁻¹
  have h4 : (homExt fun η => bivector (u η) (A η) q) = fun x =>
      (homExt u x q.1 * homExt (fun η => A η) x q.2
        - homExt u x q.2 * homExt (fun η => A η) x q.1) * (√2)⁻¹ := by
    funext x
    exact div_eq_mul_inv _ _
  have hn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have eu : homExt u ξ = u ξ := by simp [homExt, hn]
  have eA : homExt (fun η => A η) ξ = A ξ := by simp [homExt, hn]
  have hp : ∀ (α : Fin (k + 1)) (w : 𝔼 k), (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ) w = w α :=
    fun _ _ => rfl
  rw [h4, h3.fderiv]
  simp only [smul_apply, sub_apply, add_apply, ContinuousLinearMap.comp_apply, eu, eA, hp,
    smul_eq_mul, PiLp.add_apply, bivector, conformalField]
  ring

/-- The energy density of `u ∧ A ξ`, component by component. -/
theorem sum_gradNormSq_bivector (hu : IsSmoothLink 6 k u) (A : (𝔼 6) →L[ℝ] 𝔼 k) {ξ : 𝔼 6}
    (hξ : ξ ∈ sphere (0 : 𝔼 6) 1) :
    ∑ q, gradNormSq (homExt fun η => bivector (u η) (A η) q) ξ
      = ∑ i, ‖bivector (conformalField u (EuclideanSpace.single i 1) ξ) (A ξ)
        + bivector (u ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)‖ ^ 2 := by
  have h1 : ∀ q, gradNormSq (homExt fun η => bivector (u η) (A η) q) ξ
      = ∑ i, ((bivector (conformalField u (EuclideanSpace.single i 1) ξ) (A ξ)
        + bivector (u ξ) (conformalField (fun η => A η) (EuclideanSpace.single i 1) ξ)) q) ^ 2 :=
    fun q => by
      have h := sum_normSq_apply_orthonormalBasis (stdOrthonormalBasis ℝ (𝔼 6))
        (EuclideanSpace.basisFun (Fin 7) ℝ)
        (fderiv ℝ (homExt fun η => bivector (u η) (A η) q) ξ)
      rw [gradNormSq, h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.basisFun_apply, fderiv_homExt_bivector hu A hξ, Real.norm_eq_abs, sq_abs]
  simp only [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => (EuclideanSpace.real_norm_sq_eq _).symm

/-- `(p - ū) ∧ A ξ` is the odd part of `u ∧ A ξ` up to a linear function. -/
theorem exists_linear_bivector (u : (𝔼 6) → 𝔼 k) (A : (𝔼 6) →L[ℝ] 𝔼 k)
    (q : Fin (k + 1) × Fin (k + 1)) :
    ∃ a : 𝔼 6, ∀ ξ, bivector (evenPart u ξ - sphereAverage u) (A ξ) q
      = 1 / 2 * (bivector (u ξ) (A ξ) q - bivector (u (-ξ)) (A (-ξ)) q) - 0 - ⟪ξ, a⟫ := by
  refine ⟨(√2)⁻¹ • (sphereAverage u q.1 • A.adjoint (EuclideanSpace.single q.2 1)
    - sphereAverage u q.2 • A.adjoint (EuclideanSpace.single q.1 1)), fun ξ => ?_⟩
  rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    ← clm_apply_eq_inner_adjoint, ← clm_apply_eq_inner_adjoint, map_neg]
  change (((1 / 2 * (u ξ q.1 + u (-ξ) q.1)) - sphereAverage u q.1) * A ξ q.2
      - ((1 / 2 * (u ξ q.2 + u (-ξ) q.2)) - sphereAverage u q.2) * A ξ q.1) / √2
    = 1 / 2 * ((u ξ q.1 * A ξ q.2 - u ξ q.2 * A ξ q.1) / √2
      - (u (-ξ) q.1 * -(A ξ q.2) - u (-ξ) q.2 * -(A ξ q.1)) / √2) - 0 - _
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- `∫ u ∧ v = 0` for the first harmonic `v = A ξ`: the matrix `A Aᵗ` is symmetric. -/
theorem integral_bivector_firstHarmonic (hu : IsSmoothLink 6 k u)
    (q : Fin (k + 1) × Fin (k + 1)) :
    ∫ ξ, bivector (u ξ) (firstHarmonic u (ξ : 𝔼 6)) q ∂(sphereMeasure (𝔼 6)) = 0 := by
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cα : ∀ α, Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ α := fun α =>
    (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp cu
  -- `∫ ⟨ξ, a⟩ u_α = (A a)_α / 7`
  have h1 : ∀ (a : 𝔼 6) (α : Fin (k + 1)),
      ∫ ξ, u ξ α * ⟪(ξ : 𝔼 6), a⟫ ∂(sphereMeasure (𝔼 6)) = firstHarmonic u a α / 7 := by
    intro a α
    have hi : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), a⟫ : ℝ) • u ξ)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _
      ((continuous_subtype_val.inner continuous_const : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
        (⟪(ξ : 𝔼 6), a⟫ : ℝ)).smul cu)
    have h2 : ∫ ξ, u ξ α * ⟪(ξ : 𝔼 6), a⟫ ∂(sphereMeasure (𝔼 6))
        = (∫ ξ, (⟪(ξ : 𝔼 6), a⟫ : ℝ) • u ξ ∂(sphereMeasure (𝔼 6))) α := by
      refine Eq.trans ?_ ((EuclideanSpace.proj (𝕜 := ℝ) α : 𝔼 k →L[ℝ] ℝ).integral_comp_comm hi)
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => mul_comm _ _)
    rw [firstHarmonic_apply u cu a, h2]
    simp only [finrank_euclideanSpace_fin, PiLp.smul_apply, smul_eq_mul]
    push_cast
    rw [mul_div_cancel_left₀ _ (by norm_num : (7 : ℝ) ≠ 0)]
  have hi : ∀ (a : 𝔼 6) (α : Fin (k + 1)),
      Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => u ξ α * (⟪(ξ : 𝔼 6), a⟫ : ℝ))
        (sphereMeasure (𝔼 6)) := fun a α => integrable_sphere_of_continuous 6 _
    ((cα α).mul (continuous_subtype_val.inner continuous_const))
  have h3 : (fun ξ : sphere (0 : 𝔼 6) 1 => bivector (u ξ) (firstHarmonic u (ξ : 𝔼 6)) q)
      = fun ξ : sphere (0 : 𝔼 6) 1 => (√2)⁻¹ *
        (u ξ q.1 * ⟪(ξ : 𝔼 6), (firstHarmonic u).adjoint (EuclideanSpace.single q.2 1)⟫
          - u ξ q.2 * ⟪(ξ : 𝔼 6), (firstHarmonic u).adjoint (EuclideanSpace.single q.1 1)⟫) := by
    funext ξ
    rw [bivector_apply, clm_apply_eq_inner_adjoint, clm_apply_eq_inner_adjoint]
    ring
  have h4 : ∀ α β, firstHarmonic u ((firstHarmonic u).adjoint (EuclideanSpace.single β 1)) α
      = firstHarmonic u ((firstHarmonic u).adjoint (EuclideanSpace.single α 1)) β := by
    intro α β
    rw [clm_apply_eq_inner_adjoint, clm_apply_eq_inner_adjoint, real_inner_comm]
  rw [h3, integral_const_mul, integral_sub (hi _ _) (hi _ _), h1, h1, h4, sub_self, mul_zero]

end HarmonicMap
