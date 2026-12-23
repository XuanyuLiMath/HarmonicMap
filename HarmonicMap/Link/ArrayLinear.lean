module

public import HarmonicMap.Link.Array
public import HarmonicMap.Link.Stress
public import HarmonicMap.Sphere.RoundHarmonics

/-!
# The trace of the arrays `P`, `Y_b` and `Y_{Lξ}`

`main.tex` II.A.1: the pairings of `P = Y_u`, of `Y_b` for constant `b`, of `C_L`, and equation
(E.A3) for linear fields, for every `d`, `k`, `r` and `h`; shared with Part III. Traces over the
source are written in an arbitrary orthonormal basis `e`; in a singular frame of
`A = firstHarmonic u` they are the sums over the singular values in the paper.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d k : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-! ### Pairings with `P = Y_u` and with `Y_b`, `b` constant -/

/-- The scalar form with one argument `u · u = 1`. -/
theorem scalarJacobiBilin_one (hu : IsSmoothLink d k u) (h : ℝ) (q : (𝔼 d) → ℝ) :
    scalarJacobiBilin h u (fun ξ => ⟪u ξ, u ξ⟫) q
      = ∫ ξ, (h - gradNormSq (homExt u) ξ) * q ξ ∂(sphereMeasure (𝔼 d)) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have h1 : ∀ x : 𝔼 d, x ≠ 0 → homExt (fun ζ => (⟪u ζ, u ζ⟫ : ℝ)) x = 1 := fun x hx => by
    have hs : ‖x‖⁻¹ • x ∈ sphere (0 : 𝔼 d) 1 := by
      simp [norm_smul, hx]
    simp only [homExt, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp
      (hu.mapsTo_sphere _ hs), one_pow]
  have hξn : ‖(ξ : 𝔼 d)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  have hξ0 : (ξ : 𝔼 d) ≠ 0 := by intro h0; simp [h0] at hξn
  have h2 : fderiv ℝ (homExt fun ζ => (⟪u ζ, u ζ⟫ : ℝ)) (ξ : 𝔼 d) = 0 := by
    have : homExt (fun ζ => (⟪u ζ, u ζ⟫ : ℝ)) =ᶠ[nhds (ξ : 𝔼 d)] fun _ => 1 :=
      Filter.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hξ0) h1
    rw [this.fderiv_eq]; simp
  have h3 : ⟪u ξ, u ξ⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)]; norm_num
  simp only [gradInner, h2, h3, zero_apply, inner_zero_left, Finset.sum_const_zero, zero_add,
    one_mul]

/-- The scalar form with one argument `u · b`, `b` constant: `-Δ(u · b) = |∇u|² u · b`. -/
theorem scalarJacobiBilin_const (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ) (b : 𝔼 k) {q : (𝔼 d) → ℝ}
    (hq : ContDiffOn ℝ ∞ (homExt q) {0}ᶜ) :
    scalarJacobiBilin h u (fun ξ => ⟪u ξ, b⟫) q
      = h * ∫ ξ, ⟪u ξ, b⟫ * q ξ ∂(sphereMeasure (𝔼 d)) := by
  have hb : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ contDiffOn_const
  have h1 := sphere_green_identity d _ q hb hq
  have hK : ∀ ξ : sphere (0 : 𝔼 d) 1, Δ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) (ξ : 𝔼 d)
      = -(gradNormSq (homExt u) ξ) * ⟪u ξ, b⟫ := fun ξ => by
    have h2 := laplacian_homExt_CLM_comp_link u hu hharm (innerSL ℝ b) ξ ξ.2
    simpa only [innerSL_apply_apply, real_inner_comm, smul_eq_mul] using h2
  have hi := integrable_gradInner_add_mul (c := fun _ => 0) continuousOn_const hb hq
  have hw : ∀ c : (𝔼 d) → ℝ, ContinuousOn c {0}ᶜ → Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      c ξ * (⟪u ξ, b⟫ * q ξ)) (sphereMeasure (𝔼 d)) := fun c hc =>
    ((integrable_gradInner_add_mul hc hb hq).sub hi).congr
      (Filter.Eventually.of_forall fun ξ => by simp [mul_comm])
  have he := continuousOn_gradNormSq hu.contDiffOn
  rw [scalarJacobiBilin, integral_add (hi.congr (Filter.Eventually.of_forall fun ξ => by simp))
    (hw (fun ξ => h - gradNormSq (homExt u) ξ) (continuousOn_const.sub he)), h1, ← integral_neg,
    ← integral_add ?_ (hw (fun ξ => h - gradNormSq (homExt u) ξ) (continuousOn_const.sub he)),
    ← integral_const_mul]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hK, RCLike.inner_apply, conj_trivial]
    ring
  · refine (hw _ he).congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hK, RCLike.inner_apply, conj_trivial]
    ring

/-- `∫ ⟨u ∧ du, u ∧ dL⟩ = ∫ du : L = d / (d + 1) ∑_i A e_i · L e_i`, `A = firstHarmonic u`. -/
theorem integral_currentPairing_self (hu : IsSmoothLink d k u) (L : (𝔼 d) →L[ℝ] 𝔼 k)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (𝔼 d)) :
    ∫ ξ, currentPairing u u L ξ ∂(sphereMeasure (𝔼 d))
      = (d : ℝ) / (d + 1) * ∑ i, ⟪firstHarmonic u (e i), L (e i)⟫ := by
  have h : ∀ ξ : sphere (0 : 𝔼 d) 1, currentPairing u u L ξ
      = ∑ i, ⟪conformalField u (e i) ξ, L (e i)⟫ := fun ξ => by
    have hx : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
    rw [currentPairing_eq_sum_basis u u L e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (u ξ) (conformalField u _ _), inner_conformalField_eq_zero hu _ ξ.2,
      real_inner_self_eq_norm_sq, hx]
    ring
  simp only [h]
  rw [integral_finsetSum _ fun i _ => integrable_inner_field
    (contDiffOn_homExt_conformalField hu.contDiffOn _) (W := fun _ => L (e i)) contDiffOn_const]
  simp only [integral_inner_conformalField hu, ← Finset.mul_sum]

/-- (E.A1), second line, with the pairing `H(P, C_M)` of (E.A3), for the array `P = Y_u`. -/
theorem reducedBilin_self (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r h : ℝ) {g : (𝔼 d) → 𝔼 k}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (M : (𝔼 d) →L[ℝ] 𝔼 k) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (𝔼 d)) :
    reducedBilin r h u u 0 g M
      = (∫ ξ, (r * h - (r - 2) * gradNormSq (homExt u) ξ) * ⟪u ξ, g ξ⟫ ∂(sphereMeasure (𝔼 d)))
        + (h - d + 2) * ((d : ℝ) / (d + 1)) * ∑ i, ⟪firstHarmonic u (e i), M (e i)⟫ := by
  have hgu := integrable_gradInner_add_mul (c := fun _ => 0) continuousOn_const hu.contDiffOn hg
  have hug := integrable_inner_field hu.contDiffOn hg
  have heg : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt u) ξ * ⟪u ξ, g ξ⟫)
      (sphereMeasure (𝔼 d)) :=
    ((integrable_gradInner_add_mul (continuousOn_gradNormSq hu.contDiffOn) hu.contDiffOn hg).sub
      hgu).congr (Filter.Eventually.of_forall fun ξ => by simp)
  have h0 : ∀ ξ : 𝔼 d, currentPairing u g 0 ξ = 0 := fun ξ => by simp [currentPairing]
  have hz : ∀ (b : 𝔼 k) (ξ : 𝔼 d),
      conformalField u ((0 : (𝔼 d) →L[ℝ] 𝔼 k).adjoint b) ξ = 0 := fun b ξ => by
    simp [conformalField]
  rw [reducedBilin_eq hu hharm r h hu.contDiffOn hg 0 M, scalarJacobiBilin_one hu,
    integral_currentPairing_self hu M e]
  simp only [h0, hz, inner_zero_left, Finset.sum_const_zero, integral_zero, zero_add, mul_zero,
    add_zero]
  have e1 : ∫ ξ, (gradInner (homExt u) (homExt g) ξ + h * ⟪u ξ, g ξ⟫) ∂(sphereMeasure (𝔼 d))
      = (∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, g ξ⟫ ∂(sphereMeasure (𝔼 d)))
        + h * ∫ ξ, ⟪u ξ, g ξ⟫ ∂(sphereMeasure (𝔼 d)) := by
    rw [integral_add (hgu.congr (Filter.Eventually.of_forall fun ξ => by simp))
      (hug.const_mul h), integral_gradInner_link hu hharm hg, integral_const_mul]
  have e2 : ∫ ξ, (h - gradNormSq (homExt u) ξ) * ⟪u ξ, g ξ⟫ ∂(sphereMeasure (𝔼 d))
      = h * (∫ ξ, ⟪u ξ, g ξ⟫ ∂(sphereMeasure (𝔼 d)))
        - ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, g ξ⟫ ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_const_mul, ← integral_sub (hug.const_mul h) heg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
  have e3 : ∫ ξ, (r * h - (r - 2) * gradNormSq (homExt u) ξ) * ⟪u ξ, g ξ⟫ ∂(sphereMeasure (𝔼 d))
      = r * h * (∫ ξ, ⟪u ξ, g ξ⟫ ∂(sphereMeasure (𝔼 d)))
        - (r - 2) * ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, g ξ⟫ ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hug.const_mul _) (heg.const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
  rw [e1, e2, e3]
  ring

/-- (E.A1), last formula: `H^{[r]}(P) = r h - (r - 2) E`. -/
theorem reducedTrace_self (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r h : ℝ) :
    reducedTrace r h u u 0 = r * h - (r - 2) * linkEnergy u := by
  have hp : IsProbabilityMeasure (sphereMeasure (𝔼 d)) := inferInstance
  have he := integrable_sphere_of_continuousOn d _ (continuousOn_gradNormSq hu.contDiffOn)
  rw [← reducedBilin_diag, reducedBilin_self hu hharm r h hu.contDiffOn 0
    (EuclideanSpace.basisFun _ ℝ)]
  have h1 : ∀ ξ : sphere (0 : 𝔼 d) 1, (r * h - (r - 2) * gradNormSq (homExt u) ξ) * ⟪u ξ, u ξ⟫
      = r * h - (r - 2) * gradNormSq (homExt u) ξ := fun ξ => by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)]; ring
  simp only [h1, zero_apply, inner_zero_right, Finset.sum_const_zero, mul_zero, add_zero]
  rw [integral_sub (integrable_const _) (he.const_mul _), integral_const_mul (r - 2) _, linkEnergy]
  simp

/-- `H^{[r]}(Y_b, Y_g + C_M) = h ∫ (b · g + (r - 1) (u · b) (u · g))` for constant `b`. -/
theorem reducedBilin_const (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r h : ℝ) (b : 𝔼 k) {g : (𝔼 d) → 𝔼 k}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (M : (𝔼 d) →L[ℝ] 𝔼 k) :
    reducedBilin r h u (fun _ => b) 0 g M
      = h * ∫ ξ, (⟪b, g ξ⟫ + (r - 1) * (⟪u ξ, b⟫ * ⟪u ξ, g ξ⟫)) ∂(sphereMeasure (𝔼 d)) := by
  have hb : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 d => b) {0}ᶜ := contDiffOn_const
  have hq : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, g ξ⟫ : ℝ)) {0}ᶜ := hu.contDiffOn.inner ℝ hg
  have hqb : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) {0}ᶜ := hu.contDiffOn.inner ℝ hb
  have h0 : ∀ ξ : 𝔼 d, currentPairing u g 0 ξ = 0 := fun ξ => by simp [currentPairing]
  have hz : ∀ (b : 𝔼 k) (ξ : 𝔼 d),
      conformalField u ((0 : (𝔼 d) →L[ℝ] 𝔼 k).adjoint b) ξ = 0 := fun b ξ => by
    simp [conformalField]
  have hd : ∀ ξ : 𝔼 d, gradInner (homExt fun _ : 𝔼 d => b) (homExt g) ξ = 0 := fun ξ => by
    have : homExt (fun _ : 𝔼 d => b) = fun _ => b := rfl
    simp [gradInner, this]
  have hi : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => (⟪u ξ, b⟫ * ⟪u ξ, g ξ⟫ : ℝ))
      (sphereMeasure (𝔼 d)) :=
    (integrable_inner_field hq hqb).congr (Filter.Eventually.of_forall fun ξ => by simp)
  rw [reducedBilin_eq hu hharm r h hb hg 0 M, scalarJacobiBilin_const hu hharm h b hq,
    integral_currentPairing_const hu hharm b M,
    integral_add (integrable_inner_field hb hg) (hi.const_mul _), integral_const_mul]
  simp only [h0, hz, hd, inner_zero_left, Finset.sum_const_zero, integral_zero, zero_add, mul_zero,
    add_zero, integral_const_mul]
  ring

/-- (E.A2)–(E.A3):
`H(C_L, Y_g + C_M) = δ₀ (∫ ⟨u ∧ du, g ∧ dL⟩ + ∑_{i,j} (L e_i · M e_j) ∫ Z_i · Z_j)`
for every orthonormal basis `e` of the source. For `M = L` with `L e_i` orthogonal and `g = 0` this
is `δ₀ ∑_i G_i L_i²`, `G_i = ∫ |Z_i|²`. The trace dimension `r` does not enter. -/
theorem reducedBilin_conformal (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r h : ℝ) {g : (𝔼 d) → 𝔼 k}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (L M : (𝔼 d) →L[ℝ] 𝔼 k) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (𝔼 d)) :
    reducedBilin r h u (fun _ => 0) L g M
      = (h - d + 2) * ((∫ ξ, currentPairing u g L ξ ∂(sphereMeasure (𝔼 d)))
        + ∑ i, ∑ j, ⟪L (e i), M (e j)⟫
          * ∫ ξ, ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ ∂(sphereMeasure (𝔼 d))) := by
  have h0 : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 d => (0 : 𝔼 k)) {0}ᶜ := contDiffOn_const
  have hd : ∀ ξ : 𝔼 d, gradInner (homExt fun _ : 𝔼 d => (0 : 𝔼 k)) (homExt g) ξ = 0 := fun ξ => by
    have : homExt (fun _ : 𝔼 d => (0 : 𝔼 k)) = fun _ => 0 := rfl
    simp [gradInner, this]
  have hs : ∀ q : (𝔼 d) → ℝ, scalarJacobiBilin h u (fun ξ => ⟪u ξ, (0 : 𝔼 k)⟫) q = 0 := fun q => by
    have : homExt (fun _ : 𝔼 d => (0 : ℝ)) = fun _ => 0 := rfl
    simp [scalarJacobiBilin, gradInner, this]
  have hc : ∀ ξ : 𝔼 d, currentPairing u (fun _ => (0 : 𝔼 k)) M ξ = 0 := fun ξ => by
    simp [currentPairing]
  have hz : ∀ ξ : 𝔼 d, ∑ α, ⟪conformalField u (L.adjoint (EuclideanSpace.single α 1)) ξ,
        conformalField u (M.adjoint (EuclideanSpace.single α 1)) ξ⟫
      = ∑ i, ∑ j, ⟪L (e i), M (e j)⟫ * ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ :=
    fun ξ => by
      simpa only [EuclideanSpace.basisFun_apply] using
        sum_inner_conformalField_adjoint u L M (EuclideanSpace.basisFun _ ℝ) e ξ
  have hi : ∀ i j, Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ⟪L (e i), M (e j)⟫
      * ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫) (sphereMeasure (𝔼 d)) := fun i j =>
    (integrable_inner_field (contDiffOn_homExt_conformalField hu.contDiffOn _)
      (contDiffOn_homExt_conformalField hu.contDiffOn _)).const_mul _
  rw [reducedBilin_eq hu hharm r h h0 hg L M, hs]
  simp only [hd, hc, hz, inner_zero_left, mul_zero, add_zero, integral_zero, zero_add]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [integral_finsetSum _ fun j _ => hi _ j, integral_const_mul]
  ring

/-! ### Linear fields: (E.A3) -/

/-- `∫ |Lξ|² = |L|² / (d + 1)`. -/
theorem integral_normSq_clm (L : (𝔼 d) →L[ℝ] 𝔼 k) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (𝔼 d)) :
    ∫ ξ, ‖L ξ‖ ^ 2 ∂(sphereMeasure (𝔼 d)) = (∑ i, ‖L (e i)‖ ^ 2) / (d + 1) := by
  have h := sum_normSq_adjoint_eq_sphere_integral L (EuclideanSpace.basisFun _ ℝ)
  have h2 : ∑ α, ‖L.adjoint (EuclideanSpace.basisFun (Fin (k + 1)) ℝ α)‖ ^ 2
      = ∑ i, ‖L (e i)‖ ^ 2 := by
    simp only [← e.sum_sq_inner_right,
      ← (EuclideanSpace.basisFun (Fin (k + 1)) ℝ).sum_sq_inner_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [← h2, h]
  field_simp

/-- `∫ |d(Lξ)|² = d ∫ |Lξ|²`. -/
theorem integral_gradNormSq_clm (L : (𝔼 d) →L[ℝ] 𝔼 k) :
    ∫ ξ, gradNormSq (homExt fun ζ => L ζ) ξ ∂(sphereMeasure (𝔼 d))
      = d * ∫ ξ, ‖L ξ‖ ^ 2 ∂(sphereMeasure (𝔼 d)) := by
  have hl := contDiffOn_homExt_clm L
  have h := sphere_green_identity d _ _ hl hl
  simp only [gradInner_self] at h
  rw [h, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [laplacian_homExt_linear L ξ ξ.2, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp

/-- `∫ |dq|² = ∫ (d + |∇u|²) q² - 2 ∫ q (du : L)` for `q = u · Lξ`, from
`-Δq = (d + |∇u|²) q - 2 du : L`. -/
theorem integral_gradNormSq_inner_clm (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (L : (𝔼 d) →L[ℝ] 𝔼 k) :
    ∫ ξ, gradNormSq (homExt fun ζ => ⟪u ζ, L ζ⟫) ξ ∂(sphereMeasure (𝔼 d))
      = (∫ ξ, (d + gradNormSq (homExt u) ξ) * ⟪u ξ, L ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 d)))
        - 2 * ∫ ξ, ⟪u ξ, L ξ⟫ * (∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
            L (EuclideanSpace.single i 1)⟫) ∂(sphereMeasure (𝔼 d)) := by
  have hU := hu.contDiffOn
  have hl := contDiffOn_homExt_clm L
  have hq : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, L ξ⟫ : ℝ)) {0}ᶜ := hU.inner ℝ hl
  -- the weak equations of `u` and of `Lξ`, tested with `q Lξ` and `q u`
  have hV : ContDiffOn ℝ ∞ (homExt fun ζ => ⟪u ζ, L ζ⟫ • L ζ) {0}ᶜ := hq.smul hl
  have hW : ContDiffOn ℝ ∞ (homExt fun ζ => ⟪u ζ, L ζ⟫ • u ζ) {0}ᶜ := hq.smul hU
  have g1 := integral_gradInner_link hu hharm hV
  have g2 := sphere_green_identity d _ _ hl hW
  -- pointwise expansion of the two pairings
  have hp : ∀ ξ : sphere (0 : 𝔼 d) 1,
      gradInner (homExt u) (homExt fun ζ => ⟪u ζ, L ζ⟫ • L ζ) ξ
        + gradInner (homExt fun ζ => L ζ) (homExt fun ζ => ⟪u ζ, L ζ⟫ • u ζ) ξ
      = gradNormSq (homExt fun ζ => (⟪u ζ, L ζ⟫ : ℝ)) ξ
        + 2 * (⟪u ξ, L ξ⟫ * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
            L (EuclideanSpace.single i 1)⟫) := fun ξ => by
    have hξn : ‖(ξ : 𝔼 d)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hξ0 : (ξ : 𝔼 d) ≠ 0 := by intro h0; simp [h0] at hξn
    have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds (ξ : 𝔼 d) := isOpen_compl_singleton.mem_nhds hξ0
    have h1 := ((hU.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hl.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
    have h3 := ((hq.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
    have hvU : homExt u ξ = u ξ := by simp [homExt, hξn]
    have hvL : homExt (fun ζ => L ζ) ξ = L ξ := by simp [homExt, hξn]
    have hvq : homExt (fun ζ => (⟪u ζ, L ζ⟫ : ℝ)) ξ = ⟪u ξ, L ξ⟫ := by simp [homExt, hξn]
    have d1 : ∀ v, fderiv ℝ (homExt fun ζ => ⟪u ζ, L ζ⟫ • L ζ) ξ v
        = ⟪u ξ, L ξ⟫ • conformalField (fun ζ => L ζ) v ξ
          + fderiv ℝ (homExt fun ζ => (⟪u ζ, L ζ⟫ : ℝ)) ξ v • L ξ := fun v => by
      refine (congrArg (fun T => T v) (h3.fun_smul h2).fderiv).trans ?_
      simp only [hvq, hvL, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        conformalField]
    have d2 : ∀ v, fderiv ℝ (homExt fun ζ => ⟪u ζ, L ζ⟫ • u ζ) ξ v
        = ⟪u ξ, L ξ⟫ • conformalField u v ξ
          + fderiv ℝ (homExt fun ζ => (⟪u ζ, L ζ⟫ : ℝ)) ξ v • u ξ := fun v => by
      refine (congrArg (fun T => T v) (h3.fun_smul h1).fderiv).trans ?_
      simp only [hvq, hvU, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        conformalField]
    -- `∑_v ∂_v u · ∂_v (Lξ) = du : L`, because `du(ξ) = 0`
    have htr : ∑ i, ⟪conformalField u (stdOrthonormalBasis ℝ (𝔼 d) i) ξ,
          conformalField (fun ζ => L ζ) (stdOrthonormalBasis ℝ (𝔼 d) i) ξ⟫
        = ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
            L (EuclideanSpace.single i 1)⟫ := by
      have h4 := sum_inner_apply_orthonormalBasis (stdOrthonormalBasis ℝ (𝔼 d))
        (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (fderiv ℝ (homExt u) ξ) L
      simp only [EuclideanSpace.basisFun_apply] at h4
      have h5 : ∑ i, ⟪(ξ : 𝔼 d), stdOrthonormalBasis ℝ (𝔼 d) i⟫
          * ⟪conformalField u (stdOrthonormalBasis ℝ (𝔼 d) i) ξ, L ξ⟫ = 0 := by
        have h6 := fderiv_homExt_apply_self_eq_zero hU hξ0
        have h7 : fderiv ℝ (homExt u) (ξ : 𝔼 d) ξ = ∑ i, ⟪(ξ : 𝔼 d), stdOrthonormalBasis ℝ (𝔼 d) i⟫
            • conformalField u (stdOrthonormalBasis ℝ (𝔼 d) i) ξ := by
          have h8 : ∀ (T : (𝔼 d) →L[ℝ] 𝔼 k) (w : 𝔼 d), T w
              = ∑ i, ⟪w, stdOrthonormalBasis ℝ (𝔼 d) i⟫ • T (stdOrthonormalBasis ℝ (𝔼 d) i) :=
            fun T w => by
              conv_lhs => rw [← (stdOrthonormalBasis ℝ (𝔼 d)).sum_repr' w]
              simp only [map_sum, map_smul, real_inner_comm w]
          exact h8 _ _
        have h9 := congrArg (fun z => (⟪z, L ξ⟫ : ℝ)) (h7.symm.trans h6)
        simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using h9
      simp only [conformalField_clm L _ ξ.2, inner_sub_right, real_inner_smul_right,
        Finset.sum_sub_distrib, h5, sub_zero]
      exact h4
    rw [← htr, gradInner, gradInner, gradNormSq, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h10 := fderiv_homExt_inner hU hl ξ.2 (stdOrthonormalBasis ℝ (𝔼 d) i)
    rw [d1, d2, show fderiv ℝ (homExt u) (ξ : 𝔼 d) (stdOrthonormalBasis ℝ (𝔼 d) i)
        = conformalField u (stdOrthonormalBasis ℝ (𝔼 d) i) ξ from rfl,
      show fderiv ℝ (homExt fun ζ => L ζ) (ξ : 𝔼 d) (stdOrthonormalBasis ℝ (𝔼 d) i)
        = conformalField (fun ζ => L ζ) (stdOrthonormalBasis ℝ (𝔼 d) i) ξ from rfl]
    simp only [inner_add_right, real_inner_smul_right, Real.norm_eq_abs, sq_abs]
    rw [real_inner_comm (conformalField u _ _) (conformalField (fun ζ => L ζ) _ _),
      real_inner_comm (u ξ) (conformalField (fun ζ => L ζ) _ _), h10]
    ring
  have i1 := integrable_sphere_of_continuousOn d _ (continuousOn_gradInner hU hV
    isOpen_compl_singleton)
  have i2 := integrable_sphere_of_continuousOn d _ (continuousOn_gradInner hl hW
    isOpen_compl_singleton)
  have i3 := integrable_sphere_of_continuousOn d _ (continuousOn_gradNormSq hq)
  have i4 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ⟪u ξ, L ξ⟫
      * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫)
      (sphereMeasure (𝔼 d)) := by
    refine (((i1.add i2).sub i3).const_mul (1 / 2)).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hp ξ]
    ring
  have hsum : (∫ ξ, gradInner (homExt u) (homExt fun ζ => ⟪u ζ, L ζ⟫ • L ζ) ξ
        ∂(sphereMeasure (𝔼 d)))
      + ∫ ξ, gradInner (homExt fun ζ => L ζ) (homExt fun ζ => ⟪u ζ, L ζ⟫ • u ζ) ξ
        ∂(sphereMeasure (𝔼 d))
      = (∫ ξ, gradNormSq (homExt fun ζ => (⟪u ζ, L ζ⟫ : ℝ)) ξ ∂(sphereMeasure (𝔼 d)))
        + 2 * ∫ ξ, ⟪u ξ, L ξ⟫ * (∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
            L (EuclideanSpace.single i 1)⟫) ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_add i1 i2, ← integral_const_mul, ← integral_add i3 (i4.const_mul 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall hp)
  have hw : ∀ c : (𝔼 d) → ℝ, ContinuousOn c {0}ᶜ → Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      c ξ * ⟪u ξ, L ξ⟫ ^ 2) (sphereMeasure (𝔼 d)) := fun c hc =>
    ((integrable_gradInner_add_mul hc hq hq).sub
      (integrable_gradInner_add_mul (c := fun _ => 0) continuousOn_const hq hq)).congr
      (Filter.Eventually.of_forall fun ξ => by simp [pow_two])
  have e1 : ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, ⟪u ξ, L ξ⟫ • L ξ⟫ ∂(sphereMeasure (𝔼 d))
      = ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, L ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 d)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [real_inner_smul_right]; ring)
  have e2 : -∫ ξ, ⟪Δ (homExt fun ζ => L ζ) (ξ : 𝔼 d), ⟪u ξ, L ξ⟫ • u ξ⟫ ∂(sphereMeasure (𝔼 d))
      = ∫ ξ, (d : ℝ) * ⟪u ξ, L ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [laplacian_homExt_linear L ξ ξ.2, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (u ξ) (L ξ)]
    simp
    ring
  have e3 : ∫ ξ, (d + gradNormSq (homExt u) ξ) * ⟪u ξ, L ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 d))
      = (∫ ξ, (d : ℝ) * ⟪u ξ, L ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 d)))
        + ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, L ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_add (hw (fun _ => (d : ℝ)) continuousOn_const)
      (hw _ (continuousOn_gradNormSq hU))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
  rw [g1, g2, e1, e2] at hsum
  rw [e3]
  linarith

/-- `2 ∫ q (du : L) = ∫ ⟨u ∧ du, Lξ ∧ d(Lξ)⟩ + (d + 1) ∫ q² - ∫ |Lᵗ u|²`, `q = u · Lξ`: the
divergence of the tangential part of `Lᵗ u`, tested with `q`. -/
theorem two_mul_integral_inner_mul_trace (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (L : (𝔼 d) →L[ℝ] 𝔼 k) :
    2 * ∫ ξ, ⟪u ξ, L ξ⟫ * (∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
        L (EuclideanSpace.single i 1)⟫) ∂(sphereMeasure (𝔼 d))
      = (∫ ξ, currentPairing u (fun ζ => L ζ) L ξ ∂(sphereMeasure (𝔼 d)))
        + (d + 1) * (∫ ξ, ⟪u ξ, L ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 d)))
        - ∫ ξ, ‖L.adjoint (u ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 d)) := by
  have hl := contDiffOn_homExt_clm L
  have hq : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, L ξ⟫ : ℝ)) {0}ᶜ := hu.inner ℝ hl
  have hU : ∀ w : 𝔼 k, ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, w⟫ : ℝ)) {0}ᶜ := fun w =>
    hu.inner ℝ contDiffOn_const
  have hs : ∀ i : Fin (d + 1), ContDiffOn ℝ ∞
      (homExt fun ξ => (⟪u ξ, L ξ⟫ : ℝ) * ⟪u ξ, L (EuclideanSpace.single i 1)⟫) {0}ᶜ := fun i =>
    hq.mul (hU _)
  -- the divergence of the field `q Lᵗ u`
  have hdiv : ∀ i : Fin (d + 1), Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
        fderiv ℝ (homExt fun ξ => (⟪u ξ, L ξ⟫ : ℝ) * ⟪u ξ, L (EuclideanSpace.single i 1)⟫) ξ
          (EuclideanSpace.single i 1)) (sphereMeasure (𝔼 d)) := fun i =>
    integrable_sphere_of_continuousOn d _
      (((hs i).continuousOn_fderiv_of_isOpen isOpen_compl_singleton
        (by exact_mod_cast le_top)).clm_apply continuousOn_const)
  have hsum : ∑ i : Fin (d + 1), ∫ ξ,
        fderiv ℝ (homExt fun ξ => (⟪u ξ, L ξ⟫ : ℝ) * ⟪u ξ, L (EuclideanSpace.single i 1)⟫) ξ
          (EuclideanSpace.single i 1) ∂(sphereMeasure (𝔼 d))
      = d * ∫ ξ, ⟪u ξ, L ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 d)) := by
    have hw : ∀ i : Fin (d + 1), Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
        ⟪(ξ : 𝔼 d), (EuclideanSpace.single i 1 : 𝔼 d)⟫
          * ((⟪u ξ, L ξ⟫ : ℝ) * ⟪u ξ, L (EuclideanSpace.single i 1)⟫))
        (sphereMeasure (𝔼 d)) := fun i => by
      have h1 : ContDiffOn ℝ ∞ (homExt fun ξ : 𝔼 d =>
          (⟪ξ, (EuclideanSpace.single i 1 : 𝔼 d)⟫ : ℝ)) {0}ᶜ := by
        have := contDiffOn_homExt_clm (d := d) (innerSL ℝ (EuclideanSpace.single i 1 : 𝔼 d))
        simpa only [innerSL_apply_apply, real_inner_comm] using this
      exact (integrable_inner_field (hs i) h1).congr (Filter.Eventually.of_forall fun ξ => by simp)
    simp only [sphere_integral_fderiv_homExt_apply (hs _)]
    rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => hw i]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have h1 : L ξ = ∑ i, (ξ : 𝔼 d) i • L (EuclideanSpace.single i 1) := by
      have h2 : (ξ : 𝔼 d) = ∑ i, (ξ : 𝔼 d) i • (EuclideanSpace.single i 1 : 𝔼 d) := by
        simpa using ((EuclideanSpace.basisFun (Fin (d + 1)) ℝ).sum_repr (ξ : 𝔼 d)).symm
      conv_lhs => rw [h2]
      simp only [map_sum, map_smul]
    have h3 : ⟪u ξ, L ξ⟫ = ∑ i, (ξ : 𝔼 d) i * ⟪u ξ, L (EuclideanSpace.single i 1)⟫ := by
      rw [h1, inner_sum]
      exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
    calc ∑ i : Fin (d + 1), ⟪(ξ : 𝔼 d), (EuclideanSpace.single i 1 : 𝔼 d)⟫
          * ((⟪u ξ, L ξ⟫ : ℝ) * ⟪u ξ, L (EuclideanSpace.single i 1)⟫)
        = ⟪u ξ, L ξ⟫ * ∑ i, (ξ : 𝔼 d) i * ⟪u ξ, L (EuclideanSpace.single i 1)⟫ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [EuclideanSpace.inner_single_right]
          simp only [conj_trivial, one_mul]
          ring
      _ = ⟪u ξ, L ξ⟫ ^ 2 := by rw [← h3, pow_two]
  -- pointwise: `div (q Lᵗ u) = 2 q (du : L) - ⟨u ∧ du, Lξ ∧ dL⟩ + |Lᵗ u|² - q²`
  have hp : ∀ ξ : sphere (0 : 𝔼 d) 1, ∑ i : Fin (d + 1),
        fderiv ℝ (homExt fun ξ => (⟪u ξ, L ξ⟫ : ℝ) * ⟪u ξ, L (EuclideanSpace.single i 1)⟫) ξ
          (EuclideanSpace.single i 1)
      = 2 * (⟪u ξ, L ξ⟫ * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
          L (EuclideanSpace.single i 1)⟫) - currentPairing u (fun ζ => L ζ) L ξ
        + ‖L.adjoint (u ξ)‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2 := fun ξ => by
    have hξn : ‖(ξ : 𝔼 d)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hξ0 : (ξ : 𝔼 d) ≠ 0 := by intro h0; simp [h0] at hξn
    have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds (ξ : 𝔼 d) := isOpen_compl_singleton.mem_nhds hξ0
    have h1 := ((hq.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
    have hvq : homExt (fun ξ => (⟪u ξ, L ξ⟫ : ℝ)) ξ = ⟪u ξ, L ξ⟫ := by simp [homExt, hξn]
    have hterm : ∀ i : Fin (d + 1),
        fderiv ℝ (homExt fun ξ => (⟪u ξ, L ξ⟫ : ℝ) * ⟪u ξ, L (EuclideanSpace.single i 1)⟫) ξ
          (EuclideanSpace.single i 1)
        = ⟪u ξ, L ξ⟫ * ⟪conformalField u (EuclideanSpace.single i 1) ξ,
            L (EuclideanSpace.single i 1)⟫
          + ⟪u ξ, L (EuclideanSpace.single i 1)⟫
            * (⟪conformalField u (EuclideanSpace.single i 1) ξ, L ξ⟫
              + (⟪u ξ, L (EuclideanSpace.single i 1)⟫ - (ξ : 𝔼 d) i * ⟪u ξ, L ξ⟫)) := fun i => by
      have h2 := (((hU (L (EuclideanSpace.single i 1))).contDiffAt hopen).differentiableAt
        (by simp)).hasFDerivAt
      have hvU : homExt (fun ξ => (⟪u ξ, L (EuclideanSpace.single i 1)⟫ : ℝ)) ξ
          = ⟪u ξ, L (EuclideanSpace.single i 1)⟫ := by simp [homExt, hξn]
      have h3 := fderiv_homExt_inner hu hl ξ.2 (EuclideanSpace.single i 1)
      have h4 := fderiv_homExt_inner hu (f := fun _ => L (EuclideanSpace.single i 1))
        contDiffOn_const ξ.2 (EuclideanSpace.single i 1)
      have h5 : conformalField (fun _ : 𝔼 d => L (EuclideanSpace.single i 1))
          (EuclideanSpace.single i 1) (ξ : 𝔼 d) = 0 := by
        have : homExt (fun _ : 𝔼 d => L (EuclideanSpace.single i 1))
          = fun _ => L (EuclideanSpace.single i 1) := rfl
        simp [conformalField, this]
      refine (congrArg (fun T => T (EuclideanSpace.single i 1)) (h1.fun_mul h2).fderiv).trans ?_
      simp only [add_apply, smul_apply, smul_eq_mul, hvq, hvU, h3, h4, h5, inner_zero_right,
        add_zero, conformalField_clm L _ ξ.2, inner_sub_right, real_inner_smul_right,
        EuclideanSpace.inner_single_right, conj_trivial, one_mul]
    have hadj : ‖L.adjoint (u ξ)‖ ^ 2 = ∑ i, ⟪u ξ, L (EuclideanSpace.single i 1)⟫ ^ 2 := by
      rw [← (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).sum_sq_inner_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [EuclideanSpace.basisFun_apply, ContinuousLinearMap.adjoint_inner_left]
    have hrad : ⟪u ξ, L ξ⟫ = ∑ i, (ξ : 𝔼 d) i * ⟪u ξ, L (EuclideanSpace.single i 1)⟫ := by
      have h1 : L ξ = ∑ i, (ξ : 𝔼 d) i • L (EuclideanSpace.single i 1) := by
        have h2 : (ξ : 𝔼 d) = ∑ i, (ξ : 𝔼 d) i • (EuclideanSpace.single i 1 : 𝔼 d) := by
          simpa using ((EuclideanSpace.basisFun (Fin (d + 1)) ℝ).sum_repr (ξ : 𝔼 d)).symm
        conv_lhs => rw [h2]
        simp only [map_sum, map_smul]
      rw [h1, inner_sum]
      exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
    have h6 : ⟪u ξ, L ξ⟫ ^ 2
        = ∑ i, ⟪u ξ, L ξ⟫ * ((ξ : 𝔼 d) i * ⟪u ξ, L (EuclideanSpace.single i 1)⟫) := by
      rw [← Finset.mul_sum, ← hrad, pow_two]
    rw [hadj, h6, currentPairing, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hterm i]
    ring
  have hiq : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ⟪u ξ, L ξ⟫ ^ 2) (sphereMeasure (𝔼 d)) :=
    (integrable_inner_field hq hq).congr (Filter.Eventually.of_forall fun ξ => by simp [pow_two])
  have hLu : ContDiffOn ℝ ∞ (homExt fun ζ => L.adjoint (u ζ)) {0}ᶜ :=
    contDiffOn_homExt_CLM_comp L.adjoint hu
  have hia : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ‖L.adjoint (u ξ)‖ ^ 2)
      (sphereMeasure (𝔼 d)) :=
    (integrable_inner_field hLu hLu).congr (Filter.Eventually.of_forall fun ξ => by simp)
  have hic := integrable_currentPairing hu hl L
  have hit : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ⟪u ξ, L ξ⟫
      * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫)
      (sphereMeasure (𝔼 d)) := by
    refine (((((integrable_finsetSum Finset.univ fun i _ => hdiv i).add hic).sub hia).add
      hiq).const_mul (1 / 2)).congr (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hp ξ]
    ring
  have h := integral_finsetSum (μ := sphereMeasure (𝔼 d)) Finset.univ fun i _ => hdiv i
  rw [hsum] at h
  simp only [hp] at h
  have hsplit : ∀ {a b c e : sphere (0 : 𝔼 d) 1 → ℝ}, Integrable a (sphereMeasure (𝔼 d)) →
      Integrable b (sphereMeasure (𝔼 d)) → Integrable c (sphereMeasure (𝔼 d)) →
      Integrable e (sphereMeasure (𝔼 d)) →
      ∫ ξ, (2 * a ξ - b ξ + c ξ - e ξ) ∂(sphereMeasure (𝔼 d))
        = 2 * (∫ ξ, a ξ ∂(sphereMeasure (𝔼 d))) - (∫ ξ, b ξ ∂(sphereMeasure (𝔼 d)))
          + (∫ ξ, c ξ ∂(sphereMeasure (𝔼 d))) - ∫ ξ, e ξ ∂(sphereMeasure (𝔼 d)) :=
    fun {a b c e} ha hb hc he => by
      rw [integral_sub (f := fun ξ => 2 * a ξ - b ξ + c ξ) (((ha.const_mul 2).sub hb).add hc) he,
        integral_add (f := fun ξ => 2 * a ξ - b ξ) ((ha.const_mul 2).sub hb) hc,
        integral_sub (ha.const_mul 2) hb, integral_const_mul]
  rw [hsplit hit hic hia hiq] at h
  linarith

/-- The scalar form of `q = u · Lξ`:
`∫ (|dq|² + (h - |∇u|²) q²) = (h - 1) ∫ q² + ∫ |Lᵗ u|² - ∫ ⟨u ∧ du, Lξ ∧ d(Lξ)⟩`. -/
theorem scalarJacobiForm_clm (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ) (L : (𝔼 d) →L[ℝ] 𝔼 k) :
    scalarJacobiForm h u (fun ξ => ⟪u ξ, L ξ⟫)
      = (h - 1) * (∫ ξ, ⟪u ξ, L ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 d)))
        + (∫ ξ, ‖L.adjoint (u ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 d)))
        - ∫ ξ, currentPairing u (fun ζ => L ζ) L ξ ∂(sphereMeasure (𝔼 d)) := by
  have hq : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, L ξ⟫ : ℝ)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ (contDiffOn_homExt_clm L)
  have hg0 := integrable_gradInner_add_mul (c := fun _ => 0) continuousOn_const hq hq
  have hg : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      gradNormSq (homExt fun ζ => (⟪u ζ, L ζ⟫ : ℝ)) ξ) (sphereMeasure (𝔼 d)) :=
    hg0.congr (Filter.Eventually.of_forall fun ξ => by simp [gradInner_self])
  have hw : ∀ c : (𝔼 d) → ℝ, ContinuousOn c {0}ᶜ → Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      c ξ * ⟪u ξ, L ξ⟫ ^ 2) (sphereMeasure (𝔼 d)) := fun c hc =>
    ((integrable_gradInner_add_mul hc hq hq).sub hg0).congr
      (Filter.Eventually.of_forall fun ξ => by simp [pow_two])
  have he := continuousOn_gradNormSq hu.contDiffOn
  have key := integral_gradNormSq_inner_clm hu hharm L
  have key2 := two_mul_integral_inner_mul_trace hu.contDiffOn L
  have e1 : ∫ ξ, (d + gradNormSq (homExt u) ξ) * ⟪u ξ, L ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 d))
        + ∫ ξ, (h - gradNormSq (homExt u) ξ) * ⟪u ξ, L ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 d))
      = (h + d) * ∫ ξ, ⟪u ξ, L ξ⟫ ^ 2 ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_add 
        (hw (fun ξ => d + gradNormSq (homExt u) ξ) (continuousOn_const.add he))
        (hw (fun ξ => h - gradNormSq (homExt u) ξ) (continuousOn_const.sub he)),
      ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
  rw [scalarJacobiForm, integral_add hg
    (hw (fun ξ => h - gradNormSq (homExt u) ξ) (continuousOn_const.sub he))]
  linarith

/-- **(E.A3)**, the square of `Y_L = Y_{Lξ}`, for every `d` and `h`. -/
theorem reducedTrace_clm (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r h : ℝ) (L : (𝔼 d) →L[ℝ] 𝔼 k)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (𝔼 d)) :
    reducedTrace r h u (fun ξ => L ξ) 0
      = (d + h + (r - 1) * (h - 1)) / (d + 1) * (∑ i, ‖L (e i)‖ ^ 2)
        + (r - 1) * ((∫ ξ, ‖L.adjoint (u ξ)‖ ^ 2 ∂(sphereMeasure (𝔼 d)))
          - ∫ ξ, currentPairing u (fun ζ => L ζ) L ξ ∂(sphereMeasure (𝔼 d)))
        - (r - 1) * (h - 1)
          * ∫ ξ, (‖L ξ‖ ^ 2 - ⟪u ξ, L ξ⟫ ^ 2) ∂(sphereMeasure (𝔼 d)) := by
  have hq : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, L ξ⟫ : ℝ)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ (contDiffOn_homExt_clm L)
  have hlin := contDiffOn_homExt_clm L
  have hi : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ⟪u ξ, L ξ⟫ ^ 2) (sphereMeasure (𝔼 d)) :=
    (integrable_inner_field hq hq).congr (Filter.Eventually.of_forall fun ξ => by simp [pow_two])
  have hl : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ‖L ξ‖ ^ 2) (sphereMeasure (𝔼 d)) :=
    (integrable_inner_field hlin hlin).congr (Filter.Eventually.of_forall fun ξ => by simp)
  have hg : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt fun ζ => L ζ) ξ)
      (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuousOn d _ (continuousOn_gradNormSq hlin)
  have h0 : ∀ ξ : 𝔼 d, currentPairing u (fun ζ => L ζ) 0 ξ = 0 := fun ξ => by
    simp [currentPairing]
  have hz : ∀ (b : 𝔼 k) (ξ : 𝔼 d),
      conformalField u ((0 : (𝔼 d) →L[ℝ] 𝔼 k).adjoint b) ξ = 0 := fun b ξ => by
    simp [conformalField]
  rw [← reducedBilin_diag, reducedBilin_eq hu hharm r h hlin hlin 0 0, scalarJacobiBilin_self,
    scalarJacobiForm_clm hu hharm h L]
  simp only [gradInner_self, real_inner_self_eq_norm_sq]
  rw [integral_add hg (hl.const_mul h), integral_const_mul, integral_gradNormSq_clm,
    integral_sub hl hi, integral_normSq_clm L e]
  simp only [h0, hz, norm_zero, integral_zero, mul_zero, add_zero, Finset.sum_const_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- `∫ u · Lξ = (A : L) / (d + 1)` and `∫ |∇u|² u · Lξ = d (A : L) / (d + 1)`,
`A = firstHarmonic u`. -/
theorem integral_inner_clm (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (L : (𝔼 d) →L[ℝ] 𝔼 k)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (𝔼 d)) :
    ∫ ξ, ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 d))
        = (∑ i, ⟪firstHarmonic u (e i), L (e i)⟫) / (d + 1) ∧
      ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 d))
        = d * (∑ i, ⟪firstHarmonic u (e i), L (e i)⟫) / (d + 1) := by
  have hL : ∀ ξ : 𝔼 d, ⟪u ξ, L ξ⟫ = ∑ i, ⟪ξ, e i⟫ * ⟪u ξ, L (e i)⟫ := fun ξ => by
    have h : L ξ = ∑ i, ⟪e i, ξ⟫ • L (e i) := by
      conv_lhs => rw [← e.sum_repr' ξ]
      simp only [map_sum, map_smul]
    rw [h, inner_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_right, real_inner_comm]
  have hc : ∀ i, ContDiffOn ℝ ∞ (homExt fun ξ : 𝔼 d => (⟪ξ, e i⟫ : ℝ)) {0}ᶜ := fun i => by
    have := contDiffOn_homExt_clm (d := d) (innerSL ℝ (e i))
    simpa only [innerSL_apply_apply, real_inner_comm] using this
  have hb : ∀ i, ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, L (e i)⟫ : ℝ)) {0}ᶜ := fun i =>
    hu.contDiffOn.inner ℝ contDiffOn_const
  have hw : ∀ c : (𝔼 d) → ℝ, ContinuousOn c {0}ᶜ → ∀ i, Integrable
      (fun ξ : sphere (0 : 𝔼 d) 1 => c ξ * (⟪(ξ : 𝔼 d), e i⟫ * ⟪u ξ, L (e i)⟫))
      (sphereMeasure (𝔼 d)) := fun c hc' i =>
    ((integrable_gradInner_add_mul hc' (hc i) (hb i)).sub
      (integrable_gradInner_add_mul (c := fun _ => 0) continuousOn_const (hc i) (hb i))).congr
      (Filter.Eventually.of_forall fun ξ => by simp [mul_comm])
  have he := continuousOn_gradNormSq hu.contDiffOn
  constructor
  · simp only [hL]
    rw [integral_finsetSum _ fun i _ => by simpa using hw (fun _ => 1) continuousOn_const i]
    simp only [sphere_integral_inner_mul_inner hu.contDiffOn, Finset.sum_div]
  · simp only [hL, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hw _ he i, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := integral_gradNormSq_mul_inner_mul_inner hu hharm (e i) (L (e i))
    simp only [mul_comm (⟪u _, L (e i)⟫ : ℝ)] at h
    rw [h]; ring

/-- **(E.A3)**, the pairings of `P` with `Y_L + C_M`, for every `d` and `h`. -/
theorem reducedBilin_self_clm (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r h : ℝ) (L M : (𝔼 d) →L[ℝ] 𝔼 k)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (𝔼 d)) :
    reducedBilin r h u u 0 (fun ξ => L ξ) M
      = (r * h - (r - 2) * d) / (d + 1) * (∑ i, ⟪firstHarmonic u (e i), L (e i)⟫)
        + (h - d + 2) * ((d : ℝ) / (d + 1)) * ∑ i, ⟪firstHarmonic u (e i), M (e i)⟫ := by
  have hlin := contDiffOn_homExt_clm L
  have hi := integrable_inner_field hu.contDiffOn hlin
  have hei : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt u) ξ * ⟪u ξ, L ξ⟫)
      (sphereMeasure (𝔼 d)) :=
    ((integrable_gradInner_add_mul (continuousOn_gradNormSq hu.contDiffOn) hu.contDiffOn hlin).sub
      (integrable_gradInner_add_mul (c := fun _ => 0) continuousOn_const hu.contDiffOn hlin)).congr
      (Filter.Eventually.of_forall fun ξ => by simp)
  obtain ⟨h1, h2⟩ := integral_inner_clm hu hharm L e
  have e3 : ∫ ξ, (r * h - (r - 2) * gradNormSq (homExt u) ξ) * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 d))
      = r * h * (∫ ξ, ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 d)))
        - (r - 2) * ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi.const_mul _) (hei.const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only []; ring)
  rw [reducedBilin_self hu hharm r h hlin M e, e3, h1, h2]
  ring

end HarmonicMap
