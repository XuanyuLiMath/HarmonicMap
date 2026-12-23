module

public import HarmonicMap.Defs.TensorField
public import HarmonicMap.LinearAlgebra.TraceFree
public import HarmonicMap.Link.Conformal

/-!
# The second derivatives of a harmonic link

`main.tex` II.1.1 and II.A.2, in every dimension; shared with Part III. For a harmonic link
`u : S^d → S^k` with `F = du`, `Q = F Fᵗ`, `e = |∇u|²` and `N = |∇du|²`:

* `exists_hessian_frame`: at each point there are an orthogonal family `Z_i` and a symmetric
  trace-free family `B_ij` (`i, j < d`), the columns of `F` and the values of `∇du` in a tangent
  frame that diagonalizes `Fᵗ F`, whose norms and products give `e`, `tr Q²`, `N`, `Q : C` and
  `|∇e|²`;
* `gradNormSq_energyDensity_le`: `|∇e|² ≤ 4 (1 - 1/d) e N`, that is `|∇|∇u||² ≤ (1 - 1/d) |∇du|²`;
* `integral_hessianNormSq`: the integrated Bochner identity `∫ N = ∫ e² - (d - 1) ∫ e - ∫ tr Q²`.

Calculus is extrinsic: `∂_v Z_a` is the derivative of `homExt (conformalField u a)`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d k : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-! ### Smoothness and continuity -/

/-- `homExt Z_a` is smooth off the origin. -/
theorem contDiffOn_homExt_conformalField (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (a : 𝔼 d) :
    ContDiffOn ℝ ∞ (homExt (conformalField u a)) {0}ᶜ :=
  contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hu a)

/-- `|∇f|²` is continuous off the origin. -/
theorem continuousOn_gradNormSq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : (𝔼 d) → F} (hf : ContDiffOn ℝ ∞ f {0}ᶜ) : ContinuousOn (gradNormSq f) {0}ᶜ :=
  (contDiffOn_gradNormSq hf isOpen_compl_singleton).continuousOn

/-- `tr Q²` is continuous off the origin. -/
theorem continuousOn_gramNormSq (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    ContinuousOn (gramNormSq u) {0}ᶜ :=
  continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun _ _ =>
    ((contDiffOn_conformalField hu _).continuousOn.inner
      (contDiffOn_conformalField hu _).continuousOn).pow 2

/-- `|∇du|²` is continuous off the origin. -/
theorem continuousOn_hessianNormSq (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    ContinuousOn (hessianNormSq u) {0}ᶜ :=
  ((continuousOn_finsetSum _ fun _ _ =>
    continuousOn_gradNormSq (contDiffOn_homExt_conformalField hu _)).sub
      (continuousOn_gradNormSq hu)).sub (continuousOn_gramNormSq hu)

/-- `Q : C` is continuous off the origin. -/
theorem continuousOn_hessianGram (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) :
    ContinuousOn (hessianGram u) {0}ᶜ := by
  have hD : ∀ (i : Fin (d + 1)) (v : 𝔼 d), ContinuousOn
      (fun ξ => fderiv ℝ (homExt (conformalField u (EuclideanSpace.single i 1))) ξ v) {0}ᶜ :=
    fun i v => ((contDiffOn_homExt_conformalField hu _).continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton (by simp)).clm_apply continuousOn_const
  have hZ : ∀ l : Fin (d + 1), ContinuousOn
      (fun ξ => conformalField u (EuclideanSpace.single l 1) ξ) {0}ᶜ :=
    fun l => (contDiffOn_conformalField hu _).continuousOn
  unfold hessianGram
  have h : ContinuousOn (fun ξ => ∑ i : Fin (d + 1), ∑ l : Fin (d + 1), ∑ j,
      ⟪conformalField u (EuclideanSpace.single l 1) ξ,
        fderiv ℝ (homExt (conformalField u (EuclideanSpace.single i 1))) ξ
          (stdOrthonormalBasis ℝ (𝔼 d) j)⟫ ^ 2) {0}ᶜ :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
      continuousOn_finsetSum _ fun j _ => ((hZ l).inner (hD i _)).pow 2
  exact h.sub (continuousOn_gramNormSq hu)

/-! ### First and second derivatives on the sphere -/

/-- `|∇u|² = ∑_i |Z_i|²` in the standard basis. -/
theorem gradNormSq_homExt_eq_sum_conformalField (u : 𝔼 d → 𝔼 k) (ξ : 𝔼 d) :
    gradNormSq (homExt u) ξ = ∑ i, ‖conformalField u (EuclideanSpace.single i 1) ξ‖ ^ 2 := by
  have h := sum_normSq_apply_orthonormalBasis (stdOrthonormalBasis ℝ (𝔼 d))
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (fderiv ℝ (homExt u) ξ)
  simpa only [gradNormSq, conformalField, EuclideanSpace.basisFun_apply] using h

/-- `0 ≤ |∇f|²`. -/
theorem gradNormSq_nonneg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (f : E → F) (x : E) :
    0 ≤ gradNormSq f x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `∂_v (homExt Z_a) = D²(homExt u)(v, a) + ⟨ξ, v⟩ Z_a` on the sphere, since
`homExt Z_a = |x| Z_a`. -/
theorem fderiv_homExt_conformalField (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (a v : EuclideanSpace ℝ (Fin (d + 1))) {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    fderiv ℝ (homExt (conformalField u a)) ξ v
      = fderiv ℝ (fderiv ℝ (homExt u)) ξ v a + ⟪ξ, v⟫ • conformalField u a ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hopen : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∈ nhds ξ :=
    isOpen_compl_singleton.mem_nhds hξ0
  -- `homExt Z_a = |x| Z_a` near `ξ`
  have hev : homExt (conformalField u a) =ᶠ[nhds ξ] fun y => ‖y‖ • conformalField u a y := by
    filter_upwards [hopen] with y hy using homExt_conformalField u a hy
  have hN : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖y‖) ξ :=
    (contDiffAt_norm ℝ hξ0 (n := 1)).differentiableAt (by simp)
  have hZ : DifferentiableAt ℝ (conformalField u a) ξ :=
    ((contDiffOn_conformalField hu a).contDiffAt hopen).differentiableAt (by simp)
  have hgr : gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖y‖) ξ = ξ := by
    have h := gradient_comp_norm (E := EuclideanSpace ℝ (Fin (d + 1))) (fun r => r) hξ0
      differentiableAt_id
    simpa [hξn] using h
  have hNv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖y‖) ξ v = ⟪ξ, v⟫ := by
    rw [← InnerProductSpace.toDual_symm_apply]
    change ⟪gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖y‖) ξ, v⟫ = _
    rw [hgr]
  -- `∂_v Z_a = D²(homExt u)(v, a)`
  have hD : DifferentiableAt ℝ (fderiv ℝ (homExt u)) ξ :=
    ((hu.contDiffAt hopen).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have hDv : fderiv ℝ (conformalField u a) ξ v = fderiv ℝ (fderiv ℝ (homExt u)) ξ v a := by
    have h := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const a ξ)).fderiv
    change fderiv ℝ (fun y => fderiv ℝ (homExt u) y a) ξ v = _
    rw [h]; simp
  rw [hev.fderiv_eq, fderiv_fun_smul hN hZ]
  simp [hξn, hNv, hDv]

/-- `∂_v e = 2 ∑_i ⟨Z_i, ∂_v Z_i⟩` for `e = |∇u|²`, all extended with degree `0`. -/
theorem fderiv_homExt_gradNormSq (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (v : EuclideanSpace ℝ (Fin (d + 1))) {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    fderiv ℝ (homExt (gradNormSq (homExt u))) ξ v
      = 2 * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
          fderiv ℝ (homExt (conformalField u (EuclideanSpace.single i 1))) ξ v⟫ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hval : ∀ i, homExt (conformalField u (EuclideanSpace.single i 1)) ξ
      = conformalField u (EuclideanSpace.single i 1) ξ := fun i => by simp [homExt, hξn]
  have hd : ∀ i, DifferentiableAt ℝ (homExt (conformalField u (EuclideanSpace.single i 1))) ξ :=
    fun i => ((contDiffOn_homExt_conformalField hu _).contDiffAt
      (isOpen_compl_singleton.mem_nhds hξ0)).differentiableAt (by simp)
  have hfun : homExt (gradNormSq (homExt u))
      = fun x => ∑ i, ‖homExt (conformalField u (EuclideanSpace.single i 1)) x‖ ^ 2 :=
    funext fun x => gradNormSq_homExt_eq_sum_conformalField u _
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hd i).hasFDerivAt.norm_sq
  rw [hfun, h.fderiv]
  simp [hval, Finset.mul_sum]

/-- `⟨u, ∂_v Z_a⟩ = -⟨Z_v, Z_a⟩`, the derivative of `⟨u, Z_a⟩ = 0`. -/
theorem inner_fderiv_homExt_conformalField (hu : IsSmoothLink d k u)
    (a v : EuclideanSpace ℝ (Fin (d + 1))) {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ⟪u ξ, fderiv ℝ (homExt (conformalField u a)) ξ v⟫
      = -⟪conformalField u v ξ, conformalField u a ξ⟫ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hopen : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∈ nhds ξ :=
    isOpen_compl_singleton.mem_nhds hξ0
  have hU : DifferentiableAt ℝ (homExt u) ξ :=
    (hu.contDiffOn.contDiffAt hopen).differentiableAt (by simp)
  have hZ : DifferentiableAt ℝ (homExt (conformalField u a)) ξ :=
    ((contDiffOn_homExt_conformalField hu.contDiffOn a).contDiffAt hopen).differentiableAt (by simp)
  -- `⟨homExt u, homExt Z_a⟩` vanishes off the origin
  have hzero : (fun x => (⟪homExt u x, homExt (conformalField u a) x⟫ : ℝ)) =ᶠ[nhds ξ]
      fun _ => (0 : ℝ) := by
    filter_upwards [hopen] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    exact inner_conformalField_eq_zero hu a
      (by rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (𝕜 := ℝ) hx0)
  have h := fderiv_inner_apply (𝕜 := ℝ) hU hZ v
  rw [hzero.fderiv_eq] at h
  have hUξ : homExt u ξ = u ξ := by simp [homExt, hξn]
  have hZξ : homExt (conformalField u a) ξ = conformalField u a ξ := by simp [homExt, hξn]
  rw [hUξ, hZξ] at h
  simp only [fderiv_fun_const, Pi.zero_apply, zero_apply] at h
  change ⟪u ξ, _⟫ = -⟪fderiv ℝ (homExt u) ξ v, _⟫
  linarith

/-- **The Hessian of a harmonic link in a diagonal tangent frame.** `Z_i` are the columns of
`F = du` and `B_ij = ∇du(e_i, e_j)`; `B` is trace-free by the harmonic map equation. -/
theorem exists_hessian_frame (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∃ (Z : Fin d → EuclideanSpace ℝ (Fin (k + 1)))
      (B : Fin d → Fin d → EuclideanSpace ℝ (Fin (k + 1))),
      (∀ i j, i ≠ j → ⟪Z i, Z j⟫ = 0) ∧ (∀ i j, B i j = B j i) ∧ ∑ i, B i i = 0 ∧
      ∑ i, ‖Z i‖ ^ 2 = gradNormSq (homExt u) ξ ∧
      ∑ i, (‖Z i‖ ^ 2) ^ 2 = gramNormSq u ξ ∧
      ∑ i, ∑ j, ‖B i j‖ ^ 2 = hessianNormSq u ξ ∧
      ∑ i, ∑ j, ∑ l, ⟪Z l, B i j⟫ ^ 2 = hessianGram u ξ ∧
      4 * ∑ j, (∑ i, ⟪Z i, B i j⟫) ^ 2 = gradNormSq (homExt (gradNormSq (homExt u))) ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hopen : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∈ nhds ξ :=
    isOpen_compl_singleton.mem_nhds hξ0
  have hC : ContDiffAt ℝ ∞ (homExt u) ξ := hu.contDiffOn.contDiffAt hopen
  have hxξ : ⟪ξ, ξ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hξn]; norm_num
  set L := fderiv ℝ (homExt u) ξ with hL
  set A := fderiv ℝ (fderiv ℝ (homExt u)) ξ with hA
  have hT : ∀ a v, fderiv ℝ (homExt (conformalField u a)) ξ v = A v a + ⟪ξ, v⟫ • L a :=
    fun a v => fderiv_homExt_conformalField hu.contDiffOn a v hξ
  have hZ : ∀ a, conformalField u a ξ = L a := fun a => rfl
  have hsymm : ∀ v w, A v w = A w v := by
    have h := hC.isSymmSndFDerivAt (by simp)
    exact fun v w => h.eq v w
  have hLξ : L ξ = 0 := fderiv_homExt_apply_self_eq_zero hu.contDiffOn hξ0
  have hAξ : ∀ a, A ξ a = -L a := by
    intro a
    have h1 := hT a ξ
    have h2 : fderiv ℝ (homExt (conformalField u a)) ξ ξ = 0 :=
      fderiv_homExt_apply_self_eq_zero
        (contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hu.contDiffOn a)) hξ0
    rw [h2, hxξ, one_smul] at h1
    exact eq_neg_of_add_eq_zero_left h1.symm
  have hxL : ∀ a, ⟪u ξ, L a⟫ = 0 := fun a => inner_conformalField_eq_zero hu a hξ
  have hxA : ∀ v a, ⟪u ξ, A v a⟫ = -⟪L v, L a⟫ := by
    intro v a
    have h := inner_fderiv_homExt_conformalField hu a v hξ
    rw [hT, inner_add_right, inner_smul_right, hxL, mul_zero, add_zero] at h
    exact h
  have hx : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  set e₁ := EuclideanSpace.basisFun (Fin (d + 1)) ℝ with he₁
  set e₂ := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (d + 1))) with he₂
  have hE : gradNormSq (homExt u) ξ = ∑ i, ‖L (e₁ i)‖ ^ 2 := by
    rw [gradNormSq_homExt_eq_sum_conformalField]
    simp [he₁, hZ]
  have htr : ∑ j, A (e₂ j) (e₂ j) = -(∑ i, ‖L (e₁ i)‖ ^ 2) • u ξ := by
    have h1 := hharm ξ hξ
    have h2 : Δ (homExt u) ξ = ∑ j, A (e₂ j) (e₂ j) := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iteratedFDeriv_two_apply]
      simp [hA, he₂]
    have h3 : homExt u ξ = u ξ := by simp [homExt, hξn]
    rw [← h2, ← hE, eq_neg_of_add_eq_zero_left h1, h3, neg_smul]
  obtain ⟨Z, B, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    exists_traceFree_frame (d := d) (by simp) hξn hx hsymm hAξ hLξ hxL hxA e₁ e₂ htr
  have hbas : ∀ i, e₁ i = EuclideanSpace.single i 1 := fun i => by simp [he₁]
  refine ⟨Z, B, h1, h2, h3, h4.trans hE.symm, ?_, ?_, ?_, ?_⟩
  · rw [h5]; simp only [gramNormSq, hZ, hbas]
  · rw [h6, hessianNormSq, hE]
    simp only [gramNormSq, gradNormSq, hZ, hbas, hT, he₂]
  · rw [h7, hessianGram]
    simp only [gramNormSq, hZ, hbas, hT, he₂]
  · rw [h8]
    simp only [gradNormSq, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h := fderiv_homExt_gradNormSq hu.contDiffOn (e₂ j) hξ
    rw [h]
    simp only [hT, hZ, hbas]

/-! ### Pointwise consequences -/

/-- `0 ≤ |∇du|²`. -/
theorem hessianNormSq_nonneg (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : 0 ≤ hessianNormSq u ξ := by
  obtain ⟨Z, B, -, -, -, -, -, h, -, -⟩ := exists_hessian_frame hu hharm hξ
  rw [← h]; positivity

/-- `0 ≤ Q : C`. -/
theorem hessianGram_nonneg (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) : 0 ≤ hessianGram u ξ := by
  obtain ⟨Z, B, -, -, -, -, -, -, h, -⟩ := exists_hessian_frame hu hharm hξ
  rw [← h]; positivity

/-- **`|∇|∇u||² ≤ (1 - 1/d) |∇du|²`** (`main.tex` line 2786, with `5/6` for `d = 6`), multiplied by
`4 |∇u|²`. -/
theorem gradNormSq_energyDensity_le (hd : 2 ≤ d) (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    gradNormSq (homExt (gradNormSq (homExt u))) ξ
      ≤ 4 * (1 - 1 / (d : ℝ)) * gradNormSq (homExt u) ξ * hessianNormSq u ξ := by
  obtain ⟨Z, B, h1, h2, h3, h4, -, h6, -, h8⟩ := exists_hessian_frame hu hharm hξ
  have hle : ∀ l, ‖Z l‖ ^ 2 ≤ gradNormSq (homExt u) ξ := fun l => by
    rw [← h4]
    exact Finset.single_le_sum (f := fun i => ‖Z i‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ l)
  have h := sum_sq_inner_traceFree_le hd h1 h2 h3 one_pos le_rfl
    (m := gradNormSq (homExt u) ξ) (fun l => by simpa using hle l)
  simp only [zero_mul, add_zero, div_one, one_mul] at h
  rw [h4, h6] at h
  rw [← h8]
  nlinarith [h]

/-- `0 ≤ tr Q²`. -/
theorem gramNormSq_nonneg (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) : 0 ≤ gramNormSq u ξ := by
  unfold gramNormSq; positivity

/-- `tr Q² ≤ |∇u|⁴`. -/
theorem gramNormSq_le (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    gramNormSq u ξ ≤ gradNormSq (homExt u) ξ ^ 2 := by
  rw [gradNormSq_homExt_eq_sum_conformalField, sq, Finset.sum_mul_sum, gramNormSq]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact sq_le_sq' (by
    have := neg_abs_le ⟪conformalField u (EuclideanSpace.single i 1) ξ,
      conformalField u (EuclideanSpace.single j 1) ξ⟫
    have h2 := abs_real_inner_le_norm (conformalField u (EuclideanSpace.single i 1) ξ)
      (conformalField u (EuclideanSpace.single j 1) ξ)
    linarith) (real_inner_le_norm _ _)

/-! ### Integration -/

/-- The weak form of `ΔZ_i = (d - 2 - |∇u|²) Z_i` (mod `u`), summed over the standard basis: for
tangent fields `V_i`, `∑_i ∫ ⟨dZ_i, dV_i⟩ = ∫ (|∇u|² - (d - 2)) ∑_i ⟨Z_i, V_i⟩`. -/
theorem sum_integral_gradInner_conformalField (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) {V : Fin (d + 1) → (𝔼 d) → 𝔼 k}
    (hV : ∀ i, IsLinkVariation u (V i)) :
    ∫ ξ, ∑ i, gradInner (homExt (conformalField u (EuclideanSpace.single i 1))) (homExt (V i)) ξ
        ∂(sphereMeasure (𝔼 d))
      = ∫ ξ, (gradNormSq (homExt u) ξ - (d - 2))
          * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, V i ξ⟫
          ∂(sphereMeasure (𝔼 d)) := by
  have hZ : ∀ i : Fin (d + 1),
      ContDiffOn ℝ ∞ (homExt (conformalField u (EuclideanSpace.single i 1))) {0}ᶜ :=
    fun i => contDiffOn_homExt_conformalField hu.contDiffOn _
  have hip : ∀ i, ContinuousOn
      (fun ξ => ⟪conformalField u (EuclideanSpace.single i 1) ξ, homExt (V i) ξ⟫) {0}ᶜ :=
    fun i => (contDiffOn_conformalField hu.contDiffOn _).continuousOn.inner (hV i).1.continuousOn
  have hVs : ∀ i (ξ : sphere (0 : 𝔼 d) 1), homExt (V i) ξ = V i ξ := fun i ξ => by
    simp [homExt]
  have hi1 : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      gradInner (homExt (conformalField u (EuclideanSpace.single i 1))) (homExt (V i)) ξ)
      (sphereMeasure (𝔼 d)) := fun i =>
    integrable_sphere_of_continuousOn d _
      (continuousOn_gradInner (hZ i) (hV i).1 isOpen_compl_singleton)
  have hi2 : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      gradNormSq (homExt u) ξ * ⟪conformalField u (EuclideanSpace.single i 1) ξ, V i ξ⟫)
      (sphereMeasure (𝔼 d)) := fun i => by
    have := integrable_sphere_of_continuousOn d _
      ((continuousOn_gradNormSq hu.contDiffOn).mul (hip i))
    simpa only [hVs, Pi.mul_apply] using this
  have hi3 : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      ⟪conformalField u (EuclideanSpace.single i 1) ξ, V i ξ⟫) (sphereMeasure (𝔼 d)) := fun i => by
    have := integrable_sphere_of_continuousOn d _ (hip i)
    simpa only [hVs, Pi.mul_apply] using this
  have key : ∀ i, ∫ ξ, gradInner (homExt (conformalField u (EuclideanSpace.single i 1)))
        (homExt (V i)) ξ ∂(sphereMeasure (𝔼 d))
      = ∫ ξ, (gradNormSq (homExt u) ξ - (d - 2))
          * ⟪conformalField u (EuclideanSpace.single i 1) ξ, V i ξ⟫ ∂(sphereMeasure (𝔼 d)) := by
    intro i
    have h := shiftedJacobiBilin_conformalField hu hharm 0 (EuclideanSpace.single i 1) (hV i)
    have h1 : shiftedJacobiBilin 0 u (conformalField u (EuclideanSpace.single i 1)) (V i)
        = (∫ ξ, gradInner (homExt (conformalField u (EuclideanSpace.single i 1)))
              (homExt (V i)) ξ ∂(sphereMeasure (𝔼 d)))
          - ∫ ξ, gradNormSq (homExt u) ξ
              * ⟪conformalField u (EuclideanSpace.single i 1) ξ, V i ξ⟫ ∂(sphereMeasure (𝔼 d)) := by
      rw [shiftedJacobiBilin, ← integral_sub (hi1 i) (hi2 i)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only; ring)
    have h2 : ∫ ξ, (gradNormSq (homExt u) ξ - (d - 2))
          * ⟪conformalField u (EuclideanSpace.single i 1) ξ, V i ξ⟫ ∂(sphereMeasure (𝔼 d))
        = (∫ ξ, gradNormSq (homExt u) ξ
              * ⟪conformalField u (EuclideanSpace.single i 1) ξ, V i ξ⟫ ∂(sphereMeasure (𝔼 d)))
          - ((d : ℝ) - 2) * ∫ ξ, ⟪conformalField u (EuclideanSpace.single i 1) ξ, V i ξ⟫
              ∂(sphereMeasure (𝔼 d)) := by
      rw [← integral_const_mul, ← integral_sub (hi2 i) ((hi3 i).const_mul _)]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only; ring)
    rw [h1] at h; rw [h2]; linarith
  have hi4 : ∀ i, Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => (gradNormSq (homExt u) ξ - (d - 2))
      * ⟪conformalField u (EuclideanSpace.single i 1) ξ, V i ξ⟫) (sphereMeasure (𝔼 d)) := fun i =>
    ((hi2 i).sub ((hi3 i).const_mul ((d : ℝ) - 2))).congr
      (Filter.Eventually.of_forall fun ξ => by simp only [Pi.sub_apply]; ring)
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ => hi1 i, integral_finsetSum _ fun i _ => hi4 i]
  exact Finset.sum_congr rfl fun i _ => key i

/-- **The integrated Bochner identity** (`main.tex` line 941):
`∫ |∇du|² = ∫ |∇u|⁴ - (d - 1) E - ∫ tr Q²`. For `d = 6` it reads `∫ |∇du|² = (5/6) I₂ - 5 E - Z`. -/
theorem integral_hessianNormSq (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) :
    ∫ ξ, hessianNormSq u ξ ∂(sphereMeasure (𝔼 d))
      = (∫ ξ, gradNormSq (homExt u) ξ ^ 2 ∂(sphereMeasure (𝔼 d)))
        - ((d : ℝ) - 1) * (∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 d)))
        - ∫ ξ, gramNormSq u ξ ∂(sphereMeasure (𝔼 d)) := by
  have h := sum_integral_gradInner_conformalField hu hharm
    (V := fun i => conformalField u (EuclideanSpace.single i 1))
    (fun i => conformalField_isLinkVariation hu _)
  have hie : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt u) ξ)
      (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuousOn d _ (continuousOn_gradNormSq hu.contDiffOn)
  have hie2 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt u) ξ ^ 2)
      (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuousOn d _ ((continuousOn_gradNormSq hu.contDiffOn).pow 2)
  have hiq : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gramNormSq u ξ) (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuousOn d _ (continuousOn_gramNormSq hu.contDiffOn)
  have hiN : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ∑ i : Fin (d + 1),
      gradNormSq (homExt (conformalField u (EuclideanSpace.single i 1))) ξ) (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuousOn d _ (continuousOn_finsetSum _ fun _ _ =>
      continuousOn_gradNormSq (contDiffOn_homExt_conformalField hu.contDiffOn _))
  simp only [gradInner_self, real_inner_self_eq_norm_sq,
    ← gradNormSq_homExt_eq_sum_conformalField] at h
  have h2 : ∫ ξ, (gradNormSq (homExt u) ξ - (d - 2)) * gradNormSq (homExt u) ξ
        ∂(sphereMeasure (𝔼 d))
      = (∫ ξ, gradNormSq (homExt u) ξ ^ 2 ∂(sphereMeasure (𝔼 d)))
        - ((d : ℝ) - 2) * ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_const_mul, ← integral_sub hie2 (hie.const_mul _)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by simp only; ring)
  simp only [hessianNormSq]
  have hiNe : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => (∑ i : Fin (d + 1),
      gradNormSq (homExt (conformalField u (EuclideanSpace.single i 1))) ξ)
        - gradNormSq (homExt u) ξ) (sphereMeasure (𝔼 d)) := hiN.sub hie
  rw [integral_sub hiNe hiq, integral_sub hiN hie, h, h2]
  ring

end HarmonicMap
