module

public import HarmonicMap.Defs.ArrayPairing
public import HarmonicMap.Calculus.LinearHomExt
public import HarmonicMap.Link.JacobiBilin
public import HarmonicMap.Link.TensorField

/-!
# The trace of an array of variations

`main.tex` II.A.1, equations (E.A1) and (E.A2), for every `d`, `k`, `r` and `h`; shared with
Part III. The columns of `Y_f + C_L` are `(u · f) b - (u · b) f + Z_{Lᵗ b}`, `Z_a = du(∇ξ_a)`.

* `reducedBilin_eq` is the pairing `H^{[r]}(Y_f + C_L, Y_g + C_M)` for a harmonic link. The part
  `Y_f` only needs `|u| = 1`; the parts with `C_L` use that the fields `Z_a` are eigenfields
  (`shiftedJacobiBilin_conformalField`).
* `reducedTrace_add_smul` expands `H^{[r]}` on sums of arrays.
* `integral_wedgePairing_comm`: `u ∧ du` is co-closed, so `∫ ⟨u ∧ du, f ∧ dg⟩` is symmetric in
  `f, g`, and it vanishes for constant `f`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d k : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-! ### The columns of `Y_f` -/

/-- `Y_f b = (u · f) b - (u · b) f` is smooth for smooth `f`. -/
theorem contDiffOn_homExt_rotation (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {f : (𝔼 d) → 𝔼 k}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (b : 𝔼 k) :
    ContDiffOn ℝ ∞ (homExt fun ξ => ⟪u ξ, f ξ⟫ • b - ⟪u ξ, b⟫ • f ξ) {0}ᶜ := by
  have h : ContDiffOn ℝ ∞ (fun x => ⟪homExt u x, homExt f x⟫ • b
      - ⟪homExt u x, b⟫ • homExt f x) {0}ᶜ :=
    ((hu.inner ℝ hf).smul contDiffOn_const).sub ((hu.inner ℝ contDiffOn_const).smul hf)
  exact h

/-- `Y_f b` is an admissible variation. -/
theorem rotation_isLinkVariation (hu : IsSmoothLink d k u) {f : (𝔼 d) → 𝔼 k}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (b : 𝔼 k) :
    IsLinkVariation u fun ξ => ⟪u ξ, f ξ⟫ • b - ⟪u ξ, b⟫ • f ξ := by
  refine ⟨contDiffOn_homExt_rotation hu.contDiffOn hf b, fun ξ _ => ?_⟩
  simp only [inner_sub_right, inner_smul_right]
  ring

/-- The derivative of `Y_f b` in direction `v`. -/
theorem fderiv_homExt_rotation (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {f : (𝔼 d) → 𝔼 k}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (b : 𝔼 k) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) (v : 𝔼 d) :
    fderiv ℝ (homExt fun ζ => ⟪u ζ, f ζ⟫ • b - ⟪u ζ, b⟫ • f ζ) ξ v
      = fderiv ℝ (homExt fun ζ => ⟪u ζ, f ζ⟫) ξ v • b - ⟪conformalField u v ξ, b⟫ • f ξ
        - ⟪u ξ, b⟫ • conformalField f v ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ0
  have hU := ((hu.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have hF := ((hf.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have hb := hasFDerivAt_const (𝕜 := ℝ) b ξ
  have hQ : HasFDerivAt (homExt fun ζ => (⟪u ζ, f ζ⟫ : ℝ))
      (fderiv ℝ (homExt fun ζ => (⟪u ζ, f ζ⟫ : ℝ)) ξ) ξ :=
    (hU.inner ℝ hF).differentiableAt.hasFDerivAt
  have h := (hQ.fun_smul hb).fun_sub ((hU.inner ℝ hb).fun_smul hF)
  have hvU : homExt u ξ = u ξ := by simp [homExt, hξn]
  have hvF : homExt f ξ = f ξ := by simp [homExt, hξn]
  rw [show conformalField u v ξ = fderiv ℝ (homExt u) ξ v from rfl,
    show conformalField f v ξ = fderiv ℝ (homExt f) ξ v from rfl]
  refine (congrArg (fun T => T v) h.fderiv).trans ?_
  simp only [hvU, hvF, sub_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    zero_apply, inner_zero_right, zero_add, smul_zero]
  module

/-- `∂_v (u · f) = ∂_v u · f + u · ∂_v f`. -/
theorem fderiv_homExt_inner (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {f : (𝔼 d) → 𝔼 k}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) (v : 𝔼 d) :
    fderiv ℝ (homExt fun ζ => ⟪u ζ, f ζ⟫) ξ v
      = ⟪conformalField u v ξ, f ξ⟫ + ⟪u ξ, conformalField f v ξ⟫ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ0
  have h := ((hu.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt.inner ℝ
    ((hf.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  refine (congrArg (fun T => T v) h.fderiv).trans ?_
  have hvU : homExt u ξ = u ξ := by simp [homExt, hξn]
  have hvF : homExt f ξ = f ξ := by simp [homExt, hξn]
  simp only [hvU, hvF, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply, conformalField]
  ring

/-- `∑_b Y_f b · Y_g b = (k - 1) (u · f) (u · g) + f · g`. -/
theorem sum_inner_rotation (hu : IsSmoothLink d k u) (f g : (𝔼 d) → 𝔼 k)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    ∑ α, ⟪⟪u ξ, f ξ⟫ • b α - ⟪u ξ, b α⟫ • f ξ, ⟪u ξ, g ξ⟫ • b α - ⟪u ξ, b α⟫ • g ξ⟫
      = ((k : ℝ) - 1) * (⟪u ξ, f ξ⟫ * ⟪u ξ, g ξ⟫) + ⟪f ξ, g ξ⟫ := by
  have hx : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  have h := sum_inner_rotation_deriv b (u ξ) 0 0 (f ξ) 0 (g ξ) ⟪u ξ, f ξ⟫ ⟪u ξ, g ξ⟫
  simp only [smul_zero, sub_zero, inner_zero_left, inner_zero_right, norm_zero, hx,
    Fintype.card_fin] at h
  rw [h]
  push_cast
  ring

/-- `∑_b ⟨d(Y_f b), d(Y_g b)⟩ = (k - 1) ⟨dq_f, dq_g⟩ + |∇u|² f · g + ⟨df, dg⟩`, `q_f = u · f`. -/
theorem sum_gradInner_rotation (hu : IsSmoothLink d k u) {f g : (𝔼 d) → 𝔼 k}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    ∑ α, gradInner (homExt fun ζ => ⟪u ζ, f ζ⟫ • b α - ⟪u ζ, b α⟫ • f ζ)
        (homExt fun ζ => ⟪u ζ, g ζ⟫ • b α - ⟪u ζ, b α⟫ • g ζ) ξ
      = ((k : ℝ) - 1) * gradInner (homExt fun ζ => ⟪u ζ, f ζ⟫) (homExt fun ζ => ⟪u ζ, g ζ⟫) ξ
        + gradNormSq (homExt u) ξ * ⟪f ξ, g ξ⟫ + gradInner (homExt f) (homExt g) ξ := by
  have hx : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  simp only [gradInner, gradNormSq]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  set v := stdOrthonormalBasis ℝ (𝔼 d) i
  have hxy : ⟪u ξ, conformalField u v ξ⟫ = 0 := inner_conformalField_eq_zero hu v hξ
  simp only [fderiv_homExt_rotation hu.contDiffOn hf _ hξ,
    fderiv_homExt_rotation hu.contDiffOn hg _ hξ]
  rw [sum_inner_rotation_deriv b (u ξ) (conformalField u v ξ), hx, hxy, Fintype.card_fin,
    fderiv_homExt_inner hu.contDiffOn hf hξ, fderiv_homExt_inner hu.contDiffOn hg hξ]
  simp only [real_inner_comm, show fderiv ℝ (homExt u) ξ v = conformalField u v ξ from rfl,
    show fderiv ℝ (homExt f) ξ v = conformalField f v ξ from rfl,
    show fderiv ℝ (homExt g) ξ v = conformalField g v ξ from rfl,
    RCLike.inner_apply, conj_trivial]
  push_cast
  ring

/-- `∫ (⟨dV, dW⟩ + c V · W)` converges for smooth fields and a continuous weight. -/
theorem integrable_gradInner_add_mul {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {c : (𝔼 d) → ℝ} (hc : ContinuousOn c {0}ᶜ) {V W : (𝔼 d) → F}
    (hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ) (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradInner (homExt V) (homExt W) ξ
      + c ξ * ⟪V ξ, W ξ⟫) (sphereMeasure (𝔼 d)) := by
  refine (integrable_sphere_of_continuousOn d
    (fun x => gradInner (homExt V) (homExt W) x + c x * ⟪homExt V x, homExt W x⟫)
    ((continuousOn_gradInner hV hW isOpen_compl_singleton).add
      (hc.mul (hV.continuousOn.inner hW.continuousOn)))).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  have hξ : ‖(ξ : 𝔼 d)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  simp [homExt, hξ]

/-- The densities of `H` are integrable on the sphere. -/
theorem integrable_shiftedJacobiBilin {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (h : ℝ) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {V W : (𝔼 d) → F}
    (hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ) (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradInner (homExt V) (homExt W) ξ
      + (h - gradNormSq (homExt u) ξ) * ⟪V ξ, W ξ⟫) (sphereMeasure (𝔼 d)) :=
  integrable_gradInner_add_mul (continuousOn_const.sub (continuousOn_gradNormSq hu)) hV hW

/-- The product of two smooth fields is integrable on the sphere. -/
theorem integrable_inner_field {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {V W : (𝔼 d) → F} (hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ)
    (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ⟪V ξ, W ξ⟫) (sphereMeasure (𝔼 d)) := by
  refine ((integrable_gradInner_add_mul (c := fun _ => 1) continuousOn_const hV hW).sub
    (integrable_gradInner_add_mul (c := fun _ => 0) continuousOn_const hV hW)).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  simp

/-- (E.A1), polarized: `∑_b H(Y_f b, Y_g b)`. -/
theorem sum_shiftedJacobiBilin_rotation (hu : IsSmoothLink d k u) (h : ℝ) {f g : (𝔼 d) → 𝔼 k}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) :
    ∑ α, shiftedJacobiBilin h u (fun ξ => ⟪u ξ, f ξ⟫ • b α - ⟪u ξ, b α⟫ • f ξ)
        (fun ξ => ⟪u ξ, g ξ⟫ • b α - ⟪u ξ, b α⟫ • g ξ)
      = (∫ ξ, (gradInner (homExt f) (homExt g) ξ + h * ⟪f ξ, g ξ⟫) ∂(sphereMeasure (𝔼 d)))
        + ((k : ℝ) - 1) * scalarJacobiBilin h u (fun ξ => ⟪u ξ, f ξ⟫) fun ξ => ⟪u ξ, g ξ⟫ := by
  have hq : ∀ {f : (𝔼 d) → 𝔼 k}, ContDiffOn ℝ ∞ (homExt f) {0}ᶜ →
      ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, f ξ⟫ : ℝ)) {0}ᶜ := fun hf => hu.contDiffOn.inner ℝ hf
  have hi1 := integrable_gradInner_add_mul (c := fun _ => h) continuousOn_const hf hg
  have hi2 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      gradInner (homExt fun ζ => (⟪u ζ, f ζ⟫ : ℝ)) (homExt fun ζ => (⟪u ζ, g ζ⟫ : ℝ)) ξ
        + (h - gradNormSq (homExt u) ξ) * (⟪u ξ, f ξ⟫ * ⟪u ξ, g ξ⟫)) (sphereMeasure (𝔼 d)) := by
    refine (integrable_shiftedJacobiBilin h hu.contDiffOn (hq hf) (hq hg)).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp [mul_comm]
  simp only [shiftedJacobiBilin, scalarJacobiBilin]
  rw [← integral_finsetSum _ fun α _ => integrable_shiftedJacobiBilin h hu.contDiffOn
      (contDiffOn_homExt_rotation hu.contDiffOn hf _)
      (contDiffOn_homExt_rotation hu.contDiffOn hg _),
    ← integral_const_mul, ← integral_add hi1 (hi2.const_mul _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_inner_rotation hu f g b ξ.2,
    sum_gradInner_rotation hu hf hg b ξ.2]
  ring

/-! ### The pairings with `C_L` -/

/-- `Z_{Lᵗ b} = ∑_i (b · L e_i) Z_{e_i}` for every orthonormal basis `e` of the source. -/
theorem conformalField_adjoint_eq_sum (u : (𝔼 d) → 𝔼 k) (L : (𝔼 d) →L[ℝ] 𝔼 k) (b : 𝔼 k)
    {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (𝔼 d)) (ξ : 𝔼 d) :
    conformalField u (L.adjoint b) ξ = ∑ i, ⟪b, L (e i)⟫ • conformalField u (e i) ξ := by
  have h : L.adjoint b = ∑ i, ⟪b, L (e i)⟫ • e i := by
    rw [← e.sum_repr' (L.adjoint b)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  conv_lhs => rw [h]
  simp only [conformalField, map_sum, map_smul]

/-- `∑_b Z_{Lᵗ b} · Y_g b`, in an orthonormal basis `e` of the source. -/
theorem sum_inner_conformalField_rotation_basis (u g : (𝔼 d) → 𝔼 k) (L : (𝔼 d) →L[ℝ] 𝔼 k)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (𝔼 d)) (ξ : 𝔼 d) :
    ∑ α, ⟪conformalField u (L.adjoint (b α)) ξ, ⟪u ξ, g ξ⟫ • b α - ⟪u ξ, b α⟫ • g ξ⟫
      = ∑ i, (⟪u ξ, g ξ⟫ * ⟪conformalField u (e i) ξ, L (e i)⟫
      - ⟪u ξ, L (e i)⟫ * ⟪conformalField u (e i) ξ, g ξ⟫) := by
  simp only [conformalField_adjoint_eq_sum u L _ e, sum_inner, real_inner_smul_left,
    inner_sub_right, real_inner_smul_right, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 := b.sum_inner_mul_inner (conformalField u (e i) ξ) (L (e i))
  have h2 := b.sum_inner_mul_inner (u ξ) (L (e i))
  rw [← h1, ← h2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- `currentPairing` in any orthonormal basis of the source. -/
theorem currentPairing_eq_sum_basis (u f : (𝔼 d) → 𝔼 k) (L : (𝔼 d) →L[ℝ] 𝔼 k) {ι : Type*}
    [Fintype ι] (e : OrthonormalBasis ι ℝ (𝔼 d)) (ξ : 𝔼 d) :
    currentPairing u f L ξ = ∑ i, (⟪u ξ, f ξ⟫ * ⟪conformalField u (e i) ξ, L (e i)⟫
      - ⟪u ξ, L (e i)⟫ * ⟪conformalField u (e i) ξ, f ξ⟫) := by
  rw [← sum_inner_conformalField_rotation_basis u f L (EuclideanSpace.basisFun _ ℝ) e,
    sum_inner_conformalField_rotation_basis u f L (EuclideanSpace.basisFun _ ℝ)
    (EuclideanSpace.basisFun _ ℝ)]
  simp only [currentPairing, EuclideanSpace.basisFun_apply]

/-- `∑_b Z_{Lᵗ b} · Y_g b = ⟨u ∧ du, g ∧ dL⟩`. -/
theorem sum_inner_conformalField_rotation (u g : (𝔼 d) → 𝔼 k) (L : (𝔼 d) →L[ℝ] 𝔼 k)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) (ξ : 𝔼 d) :
    ∑ α, ⟪conformalField u (L.adjoint (b α)) ξ, ⟪u ξ, g ξ⟫ • b α - ⟪u ξ, b α⟫ • g ξ⟫
      = currentPairing u g L ξ := by
  rw [sum_inner_conformalField_rotation_basis u g L b (EuclideanSpace.basisFun _ ℝ)]
  simp only [currentPairing, EuclideanSpace.basisFun_apply]

/-- `∑_b Z_{Lᵗ b} · Z_{Mᵗ b} = ∑_{i,j} (L e_i · M e_j) (Z_i · Z_j)` for every orthonormal basis `e`
of the source. -/
theorem sum_inner_conformalField_adjoint (u : (𝔼 d) → 𝔼 k) (L M : (𝔼 d) →L[ℝ] 𝔼 k)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ (𝔼 d)) (ξ : 𝔼 d) :
    ∑ α, ⟪conformalField u (L.adjoint (b α)) ξ, conformalField u (M.adjoint (b α)) ξ⟫
      = ∑ i, ∑ j, ⟪L (e i), M (e j)⟫ * ⟪conformalField u (e i) ξ, conformalField u (e j) ξ⟫ := by
  simp only [conformalField_adjoint_eq_sum u _ _ e, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← b.sum_inner_mul_inner (L (e i)) (M (e j)), Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => by rw [real_inner_comm (b α) (L (e i))]; ring

/-- `currentPairing u g L` is integrable on the sphere. -/
theorem integrable_currentPairing (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {g : (𝔼 d) → 𝔼 k}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (L : (𝔼 d) →L[ℝ] 𝔼 k) :
    Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => currentPairing u g L ξ) (sphereMeasure (𝔼 d)) := by
  refine (integrable_finsetSum Finset.univ fun α _ => integrable_inner_field
    (contDiffOn_homExt_conformalField hu (L.adjoint (EuclideanSpace.basisFun _ ℝ α)))
    (contDiffOn_homExt_rotation hu hg (EuclideanSpace.basisFun _ ℝ α))).congr
    (Filter.Eventually.of_forall fun ξ => ?_)
  exact sum_inner_conformalField_rotation u g L (EuclideanSpace.basisFun _ ℝ) ξ

/-- (E.A2): `H(C_L, Y_g) = δ₀ ∫ ⟨u ∧ du, g ∧ dL⟩`, `δ₀ = h - d + 2`. -/
theorem sum_shiftedJacobiBilin_conformal_rotation (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ) {g : (𝔼 d) → 𝔼 k}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (L : (𝔼 d) →L[ℝ] 𝔼 k)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) :
    ∑ α, shiftedJacobiBilin h u (conformalField u (L.adjoint (b α)))
        (fun ξ => ⟪u ξ, g ξ⟫ • b α - ⟪u ξ, b α⟫ • g ξ)
      = (h - d + 2) * ∫ ξ, currentPairing u g L ξ ∂(sphereMeasure (𝔼 d)) := by
  simp only [shiftedJacobiBilin_conformalField hu hharm h _ (rotation_isLinkVariation hu hg _)]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun α _ =>
    integrable_inner_field (contDiffOn_homExt_conformalField hu.contDiffOn _)
      (contDiffOn_homExt_rotation hu.contDiffOn hg _)]
  simp only [sum_inner_conformalField_rotation]

/-- (E.A2): `H(C_L, C_M) = δ₀ ∫ C_L : C_M`. -/
theorem sum_shiftedJacobiBilin_conformal (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ) (L M : (𝔼 d) →L[ℝ] 𝔼 k)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (𝔼 k)) :
    ∑ α, shiftedJacobiBilin h u (conformalField u (L.adjoint (b α)))
        (conformalField u (M.adjoint (b α)))
      = (h - d + 2) * ∫ ξ, (∑ α, ⟪conformalField u (L.adjoint (b α)) ξ,
          conformalField u (M.adjoint (b α)) ξ⟫) ∂(sphereMeasure (𝔼 d)) := by
  simp only [shiftedJacobiBilin_conformalField hu hharm h _ (conformalField_isLinkVariation hu _)]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun α _ =>
    integrable_inner_field (contDiffOn_homExt_conformalField hu.contDiffOn _)
      (contDiffOn_homExt_conformalField hu.contDiffOn _)]

/-! ### Bilinearity -/

/-- `H` is symmetric. -/
theorem shiftedJacobiBilin_comm {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (h : ℝ) (u V W : E → F) : shiftedJacobiBilin h u V W = shiftedJacobiBilin h u W V := by
  simp only [shiftedJacobiBilin, gradInner_comm (homExt V), real_inner_comm (W _) (V _)]

/-- `H` is linear in the first argument on smooth fields. -/
theorem shiftedJacobiBilin_add_smul_left (h t : ℝ) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {V V' W : (𝔼 d) → 𝔼 k} (hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ)
    (hV' : ContDiffOn ℝ ∞ (homExt V') {0}ᶜ) (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ) :
    shiftedJacobiBilin h u (fun ξ => V ξ + t • V' ξ) W
      = shiftedJacobiBilin h u V W + t * shiftedJacobiBilin h u V' W := by
  simp only [shiftedJacobiBilin]
  rw [← integral_const_mul, ← integral_add (integrable_shiftedJacobiBilin h hu hV hW)
    ((integrable_shiftedJacobiBilin h hu hV' hW).const_mul t)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hξn : ‖(ξ : 𝔼 d)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  have hξ0 : (ξ : 𝔼 d) ≠ 0 := by intro h0; simp [h0] at hξn
  have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds (ξ : 𝔼 d) := isOpen_compl_singleton.mem_nhds hξ0
  have h1 := ((hV.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((hV'.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have h3 : fderiv ℝ (homExt fun ζ => V ζ + t • V' ζ) ξ
      = fderiv ℝ (homExt V) ξ + t • fderiv ℝ (homExt V') ξ := (h1.add (h2.const_smul t)).fderiv
  simp only [gradInner, h3, add_apply, smul_apply, inner_add_left, real_inner_smul_left,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- `H` is additive in the first argument on smooth fields. -/
theorem shiftedJacobiBilin_add_left (h : ℝ) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {V V' W : (𝔼 d) → 𝔼 k} (hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ)
    (hV' : ContDiffOn ℝ ∞ (homExt V') {0}ᶜ) (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ) :
    shiftedJacobiBilin h u (fun ξ => V ξ + V' ξ) W
      = shiftedJacobiBilin h u V W + shiftedJacobiBilin h u V' W := by
  simpa only [one_smul, one_mul] using shiftedJacobiBilin_add_smul_left h 1 hu hV hV' hW

/-- `H(V + V', W + W')` in four terms. -/
theorem shiftedJacobiBilin_add_add (h : ℝ) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {V V' W W' : (𝔼 d) → 𝔼 k} (hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ)
    (hV' : ContDiffOn ℝ ∞ (homExt V') {0}ᶜ) (hW : ContDiffOn ℝ ∞ (homExt W) {0}ᶜ)
    (hW' : ContDiffOn ℝ ∞ (homExt W') {0}ᶜ) :
    shiftedJacobiBilin h u (fun ξ => V ξ + V' ξ) (fun ξ => W ξ + W' ξ)
      = shiftedJacobiBilin h u V W + shiftedJacobiBilin h u V' W + shiftedJacobiBilin h u W' V
        + shiftedJacobiBilin h u V' W' := by
  have hWW : ContDiffOn ℝ ∞ (homExt fun ξ => W ξ + W' ξ) {0}ᶜ := hW.add hW'
  rw [shiftedJacobiBilin_add_left h hu hV hV' hWW, shiftedJacobiBilin_comm h u V,
    shiftedJacobiBilin_comm h u V', shiftedJacobiBilin_add_left h hu hW hW' hV,
    shiftedJacobiBilin_add_left h hu hW hW' hV', shiftedJacobiBilin_comm h u W V,
    shiftedJacobiBilin_comm h u W V', shiftedJacobiBilin_comm h u W' V']
  ring

/-- The scalar form is linear in the first argument on smooth functions. -/
theorem scalarJacobiBilin_add_smul_left (h t : ℝ) (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {p p' q s : (𝔼 d) → ℝ} (hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ)
    (hp' : ContDiffOn ℝ ∞ (homExt p') {0}ᶜ) (hq : ContDiffOn ℝ ∞ (homExt q) {0}ᶜ)
    (hs : ∀ ξ, s ξ = p ξ + t * p' ξ) :
    scalarJacobiBilin h u s q = scalarJacobiBilin h u p q + t * scalarJacobiBilin h u p' q := by
  have hi : ∀ {p : (𝔼 d) → ℝ}, ContDiffOn ℝ ∞ (homExt p) {0}ᶜ →
      Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradInner (homExt p) (homExt q) ξ
        + (h - gradNormSq (homExt u) ξ) * (p ξ * q ξ)) (sphereMeasure (𝔼 d)) := fun hp =>
    (integrable_shiftedJacobiBilin h hu hp hq).congr
      (Filter.Eventually.of_forall fun ξ => by simp [mul_comm])
  obtain rfl : s = fun ξ => p ξ + t * p' ξ := funext hs
  simp only [scalarJacobiBilin]
  rw [← integral_const_mul, ← integral_add (hi hp) ((hi hp').const_mul t)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hξn : ‖(ξ : 𝔼 d)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  have hξ0 : (ξ : 𝔼 d) ≠ 0 := by intro h0; simp [h0] at hξn
  have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds (ξ : 𝔼 d) := isOpen_compl_singleton.mem_nhds hξ0
  have h1 := ((hp.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((hp'.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
  have h3 : fderiv ℝ (homExt fun ζ => p ζ + t * p' ζ) ξ
      = fderiv ℝ (homExt p) ξ + t • fderiv ℝ (homExt p') ξ := (h1.add (h2.const_smul t)).fderiv
  simp only [gradInner, h3, add_apply, smul_apply, inner_add_left, real_inner_smul_left,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- `scalarJacobiForm` is the diagonal of `scalarJacobiBilin`. -/
theorem scalarJacobiBilin_self (h : ℝ) (u : (𝔼 d) → 𝔼 k) (q : (𝔼 d) → ℝ) :
    scalarJacobiBilin h u q q = scalarJacobiForm h u q := by
  simp only [scalarJacobiBilin, scalarJacobiForm, gradInner_self, pow_two]

/-- **(E.A1)–(E.A2), polarized.** The pairing `H^{[r]}(Y_f + C_L, Y_g + C_M)` for a harmonic
link, with `δ₀ = h - d + 2`. -/
theorem reducedBilin_eq (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r h : ℝ) {f g : (𝔼 d) → 𝔼 k}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    (L M : (𝔼 d) →L[ℝ] 𝔼 k) :
    reducedBilin r h u f L g M
      = (∫ ξ, (gradInner (homExt f) (homExt g) ξ + h * ⟪f ξ, g ξ⟫) ∂(sphereMeasure (𝔼 d)))
        + (r - 1) * scalarJacobiBilin h u (fun ξ => ⟪u ξ, f ξ⟫) (fun ξ => ⟪u ξ, g ξ⟫)
        + (h - d + 2) * ((∫ ξ, currentPairing u g L ξ ∂(sphereMeasure (𝔼 d)))
          + ∫ ξ, currentPairing u f M ξ ∂(sphereMeasure (𝔼 d)))
        + (h - d + 2) * ∫ ξ, (∑ α, ⟪conformalField u (L.adjoint (EuclideanSpace.single α 1)) ξ,
            conformalField u (M.adjoint (EuclideanSpace.single α 1)) ξ⟫)
          ∂(sphereMeasure (𝔼 d)) := by
  have hb : ∀ α, EuclideanSpace.basisFun (Fin (k + 1)) ℝ α = EuclideanSpace.single α 1 :=
    fun α => EuclideanSpace.basisFun_apply _ _ _
  have e : ∀ α, shiftedJacobiBilin h u (arrayColumn u f L (EuclideanSpace.single α 1))
        (arrayColumn u g M (EuclideanSpace.single α 1))
      = shiftedJacobiBilin h u
          (fun ξ => ⟪u ξ, f ξ⟫ • EuclideanSpace.single α 1 - ⟪u ξ, EuclideanSpace.single α 1⟫ • f ξ)
          (fun ξ => ⟪u ξ, g ξ⟫ • EuclideanSpace.single α 1 - ⟪u ξ, EuclideanSpace.single α 1⟫ • g ξ)
        + shiftedJacobiBilin h u (conformalField u (L.adjoint (EuclideanSpace.single α 1)))
          (fun ξ => ⟪u ξ, g ξ⟫ • EuclideanSpace.single α 1 - ⟪u ξ, EuclideanSpace.single α 1⟫ • g ξ)
        + shiftedJacobiBilin h u (conformalField u (M.adjoint (EuclideanSpace.single α 1)))
          (fun ξ => ⟪u ξ, f ξ⟫ • EuclideanSpace.single α 1 - ⟪u ξ, EuclideanSpace.single α 1⟫ • f ξ)
        + shiftedJacobiBilin h u (conformalField u (L.adjoint (EuclideanSpace.single α 1)))
          (conformalField u (M.adjoint (EuclideanSpace.single α 1))) := fun α => by
    have hF := contDiffOn_homExt_rotation hu.contDiffOn hf (EuclideanSpace.single α 1)
    have hG := contDiffOn_homExt_rotation hu.contDiffOn hg (EuclideanSpace.single α 1)
    have hL := contDiffOn_homExt_conformalField hu.contDiffOn
      (L.adjoint (EuclideanSpace.single α 1))
    have hM := contDiffOn_homExt_conformalField hu.contDiffOn
      (M.adjoint (EuclideanSpace.single α 1))
    exact shiftedJacobiBilin_add_add h hu.contDiffOn hF hL hG hM
  have h1 := sum_shiftedJacobiBilin_rotation hu h hf hg (EuclideanSpace.basisFun _ ℝ)
  have h2 := sum_shiftedJacobiBilin_conformal_rotation hu hharm h hg L (EuclideanSpace.basisFun _ ℝ)
  have h3 := sum_shiftedJacobiBilin_conformal_rotation hu hharm h hf M (EuclideanSpace.basisFun _ ℝ)
  have h4 := sum_shiftedJacobiBilin_conformal hu hharm h L M (EuclideanSpace.basisFun _ ℝ)
  simp only [hb] at h1 h2 h3 h4
  rw [reducedBilin, Finset.sum_congr rfl fun α _ => e α, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3, h4]
  ring

/-- `H^{[r]}(W) = H^{[r]}(W, W)`. -/
theorem reducedBilin_diag (r h : ℝ) (u f : (𝔼 d) → 𝔼 k) (L : (𝔼 d) →L[ℝ] 𝔼 k) :
    reducedBilin r h u f L f L = reducedTrace r h u f L := by
  simp only [reducedBilin, reducedTrace, shiftedJacobiBilin_self, scalarJacobiBilin,
    scalarJacobiForm, gradInner_self, pow_two]

/-! ### Bilinearity and the special arrays -/

/-- `H^{[r]}` is symmetric. -/
theorem reducedBilin_comm (r h : ℝ) (u f g : (𝔼 d) → 𝔼 k) (L M : (𝔼 d) →L[ℝ] 𝔼 k) :
    reducedBilin r h u f L g M = reducedBilin r h u g M f L := by
  simp only [reducedBilin, shiftedJacobiBilin_comm h u (arrayColumn u f L _), scalarJacobiBilin,
    gradInner_comm (homExt fun ξ => ⟪u ξ, f ξ⟫), mul_comm (⟪u _, f _⟫ : ℝ)]

/-- `Y_{f + t g} + C_{L + t M} = (Y_f + C_L) + t (Y_g + C_M)`. -/
theorem arrayColumn_add_smul (u f g : (𝔼 d) → 𝔼 k) (L M : (𝔼 d) →L[ℝ] 𝔼 k) (t : ℝ) (b : 𝔼 k) :
    arrayColumn u (fun ξ => f ξ + t • g ξ) (L + t • M) b
      = fun ξ => arrayColumn u f L b ξ + t • arrayColumn u g M b ξ := by
  funext ξ
  simp only [arrayColumn, conformalField, map_add, map_smulₛₗ, add_apply, smul_apply,
    inner_add_right,
    inner_smul_right, conj_trivial, RingHom.id_apply]
  module

/-- The columns `(Y_f + C_L) b` are smooth. -/
theorem contDiffOn_homExt_arrayColumn (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) {f : (𝔼 d) → 𝔼 k}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (L : (𝔼 d) →L[ℝ] 𝔼 k) (b : 𝔼 k) :
    ContDiffOn ℝ ∞ (homExt (arrayColumn u f L b)) {0}ᶜ :=
  (contDiffOn_homExt_rotation hu hf b).add (contDiffOn_homExt_conformalField hu _)

/-- `H^{[r]}` is linear in the first array. -/
theorem reducedBilin_add_smul_left (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (r h t : ℝ)
    {f g e : (𝔼 d) → 𝔼 k} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (he : ContDiffOn ℝ ∞ (homExt e) {0}ᶜ)
    (L M N : (𝔼 d) →L[ℝ] 𝔼 k) :
    reducedBilin r h u (fun ξ => f ξ + t • g ξ) (L + t • M) e N
      = reducedBilin r h u f L e N + t * reducedBilin r h u g M e N := by
  have hs : scalarJacobiBilin h u (fun ξ => ⟪u ξ, f ξ + t • g ξ⟫) (fun ξ => ⟪u ξ, e ξ⟫)
      = scalarJacobiBilin h u (fun ξ => ⟪u ξ, f ξ⟫) (fun ξ => ⟪u ξ, e ξ⟫)
        + t * scalarJacobiBilin h u (fun ξ => ⟪u ξ, g ξ⟫) fun ξ => ⟪u ξ, e ξ⟫ :=
    scalarJacobiBilin_add_smul_left h t hu (hu.inner ℝ hf) (hu.inner ℝ hg) (hu.inner ℝ he)
      (fun ξ => by rw [inner_add_right, real_inner_smul_right])
  simp only [reducedBilin, hs, arrayColumn_add_smul, shiftedJacobiBilin_add_smul_left h t hu
    (contDiffOn_homExt_arrayColumn hu hf L _) (contDiffOn_homExt_arrayColumn hu hg M _)
    (contDiffOn_homExt_arrayColumn hu he N _), Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- `H^{[r]}(W + t W') = H^{[r]}(W) + 2 t H^{[r]}(W, W') + t² H^{[r]}(W')`. -/
theorem reducedTrace_add_smul (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (r h t : ℝ)
    {f g : (𝔼 d) → 𝔼 k} (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ)
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) (L M : (𝔼 d) →L[ℝ] 𝔼 k) :
    reducedTrace r h u (fun ξ => f ξ + t • g ξ) (L + t • M)
      = reducedTrace r h u f L + 2 * t * reducedBilin r h u f L g M
        + t ^ 2 * reducedTrace r h u g M := by
  have hfg : ContDiffOn ℝ ∞ (homExt fun ξ => f ξ + t • g ξ) {0}ᶜ := hf.add (hg.const_smul t)
  rw [← reducedBilin_diag, reducedBilin_add_smul_left hu r h t hf hg hfg,
    reducedBilin_comm r h u f, reducedBilin_comm r h u g,
    reducedBilin_add_smul_left hu r h t hf hg hf, reducedBilin_add_smul_left hu r h t hf hg hg,
    reducedBilin_diag, reducedBilin_diag, reducedBilin_comm r h u g f]
  ring

/-! ### The current -/

/-- For linear `g` the density `⟨u ∧ du, f ∧ dg⟩` is `currentPairing`. -/
theorem wedgePairing_clm (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (f : (𝔼 d) → 𝔼 k)
    (M : (𝔼 d) →L[ℝ] 𝔼 k) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    wedgePairing u f (fun ζ => M ζ) ξ = currentPairing u f M ξ := by
  -- the radial terms vanish, because `du(ξ) = 0`
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξ
  have h0 : ∑ i, ξ i • conformalField u (EuclideanSpace.single i 1) ξ = 0 := by
    have h1 : ∀ (T : (𝔼 d) →L[ℝ] 𝔼 k) (w : 𝔼 d),
        ∑ i, w i • T (EuclideanSpace.single i 1) = T w := fun T w => by
      have h1 : w = ∑ i, w i • (EuclideanSpace.single i 1 : 𝔼 d) := by
        simpa using ((EuclideanSpace.basisFun (Fin (d + 1)) ℝ).sum_repr w).symm
      conv_rhs => rw [h1]
      simp only [map_sum, map_smul]
    exact (h1 (fderiv ℝ (homExt u) ξ) ξ).trans (fderiv_homExt_apply_self_eq_zero hu hξ0)
  have h4 : ∀ w : 𝔼 k, ∑ i, ξ i * ⟪conformalField u (EuclideanSpace.single i 1) ξ, w⟫ = 0 :=
    fun w => by
      have := congrArg (fun z => (⟪z, w⟫ : ℝ)) h0
      simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using this
  have h5 : ∀ i, ⟪ξ, (EuclideanSpace.single i 1 : 𝔼 d)⟫ = ξ i := fun i => by
    rw [EuclideanSpace.inner_single_right]; simp
  simp only [wedgePairing, currentPairing, conformalField_clm M _ hξ, h5, inner_sub_right,
    real_inner_smul_right]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  have h6 : ∀ i, ⟪u ξ, f ξ⟫ * (⟪conformalField u (EuclideanSpace.single i 1) ξ,
          M (EuclideanSpace.single i 1)⟫
          - ξ i * ⟪conformalField u (EuclideanSpace.single i 1) ξ, M ξ⟫)
        - (⟪u ξ, M (EuclideanSpace.single i 1)⟫ - ξ i * ⟪u ξ, M ξ⟫)
          * ⟪conformalField u (EuclideanSpace.single i 1) ξ, f ξ⟫
        - (⟪u ξ, f ξ⟫ * ⟪conformalField u (EuclideanSpace.single i 1) ξ,
            M (EuclideanSpace.single i 1)⟫
          - ⟪u ξ, M (EuclideanSpace.single i 1)⟫
            * ⟪conformalField u (EuclideanSpace.single i 1) ξ, f ξ⟫)
      = ⟪u ξ, M ξ⟫ * (ξ i * ⟪conformalField u (EuclideanSpace.single i 1) ξ, f ξ⟫)
        - ⟪u ξ, f ξ⟫ * (ξ i * ⟪conformalField u (EuclideanSpace.single i 1) ξ, M ξ⟫) :=
    fun i => by ring
  rw [Finset.sum_congr rfl fun i _ => h6 i, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, h4, h4]
  ring

/-- `∫ ⟨du, dg⟩ = ∫ |∇u|² u · g`, the weak form of the equation of a harmonic link. -/
theorem integral_gradInner_link (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {g : (𝔼 d) → 𝔼 k}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, gradInner (homExt u) (homExt g) ξ ∂(sphereMeasure (𝔼 d))
      = ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, g ξ⟫ ∂(sphereMeasure (𝔼 d)) := by
  rw [sphere_green_identity d u g hu.contDiffOn hg, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have h : Δ (homExt u) (ξ : 𝔼 d) = -(gradNormSq (homExt u) ξ) • u ξ :=
    laplacian_homExt_CLM_comp_link u hu hharm (ContinuousLinearMap.id ℝ _) ξ ξ.2
  simp only [h, inner_smul_left, conj_trivial, neg_mul, neg_neg]

/-- `u ∧ du` is co-closed: `∫ ⟨u ∧ du, f ∧ dg⟩` is symmetric in `f, g`. -/
theorem integral_wedgePairing_comm (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {f g : (𝔼 d) → 𝔼 k}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, wedgePairing u f g ξ ∂(sphereMeasure (𝔼 d))
      = ∫ ξ, wedgePairing u g f ξ ∂(sphereMeasure (𝔼 d)) := by
  have hU := hu.contDiffOn
  -- the field `W = (u · f) g - (u · g) f`
  have hW : ContDiffOn ℝ ∞ (homExt fun ζ => ⟪u ζ, f ζ⟫ • g ζ - ⟪u ζ, g ζ⟫ • f ζ) {0}ᶜ :=
    ((hU.inner ℝ hf).smul hg).sub ((hU.inner ℝ hg).smul hf)
  have hcont : ∀ {f g : (𝔼 d) → 𝔼 k}, ContDiffOn ℝ ∞ (homExt f) {0}ᶜ →
      ContDiffOn ℝ ∞ (homExt g) {0}ᶜ → Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
        wedgePairing u f g ξ) (sphereMeasure (𝔼 d)) := fun {f g} hf hg => by
    have hD : ∀ {f : (𝔼 d) → 𝔼 k}, ContDiffOn ℝ ∞ (homExt f) {0}ᶜ → ∀ v : 𝔼 d,
        ContinuousOn (conformalField f v) {0}ᶜ := fun hf v =>
      (hf.continuousOn_fderiv_of_isOpen isOpen_compl_singleton
        (by exact_mod_cast le_top)).clm_apply continuousOn_const
    refine (integrable_sphere_of_continuousOn d (fun x => ∑ i : Fin (d + 1),
      (⟪homExt u x, homExt f x⟫ * ⟪conformalField u (EuclideanSpace.single i 1) x,
          conformalField g (EuclideanSpace.single i 1) x⟫
        - ⟪homExt u x, conformalField g (EuclideanSpace.single i 1) x⟫
          * ⟪conformalField u (EuclideanSpace.single i 1) x, homExt f x⟫))
      (continuousOn_finsetSum _ fun i _ =>
        ((hU.continuousOn.inner hf.continuousOn).mul ((hD hU _).inner (hD hg _))).sub
          ((hU.continuousOn.inner (hD hg _)).mul ((hD hU _).inner hf.continuousOn)))).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    have hξ : ‖(ξ : 𝔼 d)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    simp [homExt, hξ, wedgePairing]
  rw [← sub_eq_zero, ← integral_sub (hcont hf hg) (hcont hg hf)]
  have hp : ∀ ξ : sphere (0 : 𝔼 d) 1, wedgePairing u f g ξ - wedgePairing u g f ξ
      = gradInner (homExt u) (homExt fun ζ => ⟪u ζ, f ζ⟫ • g ζ - ⟪u ζ, g ζ⟫ • f ζ) ξ := fun ξ => by
    have hξn : ‖(ξ : 𝔼 d)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hξ0 : (ξ : 𝔼 d) ≠ 0 := by intro h0; simp [h0] at hξn
    have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds (ξ : 𝔼 d) := isOpen_compl_singleton.mem_nhds hξ0
    have h1 := ((hU.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
    have h2 := ((hf.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
    have h3 := ((hg.contDiffAt hopen).differentiableAt (by simp)).hasFDerivAt
    have h := ((h1.inner ℝ h2).fun_smul h3).fun_sub ((h1.inner ℝ h3).fun_smul h2)
    have hvU : homExt u ξ = u ξ := by simp [homExt, hξn]
    have hvF : homExt f ξ = f ξ := by simp [homExt, hξn]
    have hvG : homExt g ξ = g ξ := by simp [homExt, hξn]
    have hd : ∀ v, fderiv ℝ (homExt fun ζ => ⟪u ζ, f ζ⟫ • g ζ - ⟪u ζ, g ζ⟫ • f ζ) ξ v
        = ⟪u ξ, f ξ⟫ • conformalField g v ξ
          + (⟪u ξ, conformalField f v ξ⟫ + ⟪conformalField u v ξ, f ξ⟫) • g ξ
          - (⟪u ξ, g ξ⟫ • conformalField f v ξ
          + (⟪u ξ, conformalField g v ξ⟫ + ⟪conformalField u v ξ, g ξ⟫) • f ξ) := fun v => by
      refine (congrArg (fun T => T v) h.fderiv).trans ?_
      simp only [hvU, hvF, hvG, sub_apply, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, conformalField]
    rw [gradInner, sum_inner_apply_orthonormalBasis (stdOrthonormalBasis ℝ (𝔼 d))
      (EuclideanSpace.basisFun _ ℝ)]
    simp only [wedgePairing, EuclideanSpace.basisFun_apply, hd,
      show ∀ v, fderiv ℝ (homExt u) (ξ : 𝔼 d) v = conformalField u v ξ from fun _ => rfl,
      ← Finset.sum_sub_distrib, inner_sub_right, inner_add_right, real_inner_smul_right]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [hp]
  rw [integral_gradInner_link hu hharm hW]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [inner_sub_right, real_inner_smul_right, Pi.zero_apply]
  ring

/-- `∫ ⟨u ∧ du, Mξ ∧ d(Lξ)⟩` is symmetric in `L, M`. -/
theorem integral_currentPairing_comm (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (L M : (𝔼 d) →L[ℝ] 𝔼 k) :
    ∫ ξ, currentPairing u (fun ζ => M ζ) L ξ ∂(sphereMeasure (𝔼 d))
      = ∫ ξ, currentPairing u (fun ζ => L ζ) M ξ ∂(sphereMeasure (𝔼 d)) := by
  have h := integral_wedgePairing_comm hu hharm (contDiffOn_homExt_clm M) (contDiffOn_homExt_clm L)
  rwa [integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      wedgePairing_clm hu.contDiffOn (fun ζ => M ζ) L ξ.2),
    integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      wedgePairing_clm hu.contDiffOn (fun ζ => L ζ) M ξ.2)] at h

/-- `∫ ⟨u ∧ du, b ∧ d(Lξ)⟩ = 0` for constant `b`. -/
theorem integral_currentPairing_const (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b : 𝔼 k) (L : (𝔼 d) →L[ℝ] 𝔼 k) :
    ∫ ξ, currentPairing u (fun _ => b) L ξ ∂(sphereMeasure (𝔼 d)) = 0 := by
  have hb : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 d => b) {0}ᶜ := contDiffOn_const
  have h := integral_wedgePairing_comm hu hharm hb (contDiffOn_homExt_clm L)
  have h0 : ∀ v ξ, conformalField (fun _ : 𝔼 d => b) v ξ = 0 := fun v ξ => by
    have : homExt (fun _ : 𝔼 d => b) = fun _ => b := rfl
    simp [conformalField, this]
  have h1 : ∀ ξ, wedgePairing u (fun ζ => L ζ) (fun _ => b) ξ = 0 := fun ξ => by
    simp [wedgePairing, h0]
  rw [integral_congr_ae (Filter.Eventually.of_forall fun ξ =>
      wedgePairing_clm hu.contDiffOn (fun _ => b) L ξ.2)] at h
  rw [h]
  simp [h1]

end HarmonicMap
