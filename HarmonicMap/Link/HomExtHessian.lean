module

public import HarmonicMap.Link.Hessian
public import HarmonicMap.Sphere.Green

/-!
# The Hessian of the degree-zero extension of a function

Second derivatives of `homExt w` on the unit sphere of `ℝ^{d+1}`, in the coordinate vectors, and
the derivatives of the components `X_i = ∂_i (homExt w)` and of the Laplacian.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ψ : (𝔼 d) → ℝ}

/-- The derivative of `homExt (∂_a (homExt w))` on the sphere, for any target space. -/
theorem fderiv_homExt_conformalField' {w : (𝔼 d) → F}
    (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) (a v : 𝔼 d) {ξ : 𝔼 d} (hξ : ξ ∈ sphere 0 1) :
    fderiv ℝ (homExt (conformalField w a)) ξ v
      = fderiv ℝ (fderiv ℝ (homExt w)) ξ v a + ⟪ξ, v⟫ • conformalField w a ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ0
  have hev : homExt (conformalField w a) =ᶠ[nhds ξ] fun y => ‖y‖ • conformalField w a y := by
    filter_upwards [hopen] with y hy using homExt_conformalField w a hy
  have hN : DifferentiableAt ℝ (fun y : 𝔼 d => ‖y‖) ξ :=
    (contDiffAt_norm ℝ hξ0 (n := 1)).differentiableAt (by simp)
  have hZ : DifferentiableAt ℝ (conformalField w a) ξ :=
    ((contDiffOn_conformalField hw a).contDiffAt hopen).differentiableAt (by simp)
  have hgr : gradient (fun y : 𝔼 d => ‖y‖) ξ = ξ := by
    have h := gradient_comp_norm (E := 𝔼 d) (fun r => r) hξ0 differentiableAt_id
    simpa [hξn] using h
  have hNv : fderiv ℝ (fun y : 𝔼 d => ‖y‖) ξ v = ⟪ξ, v⟫ := by
    rw [← InnerProductSpace.toDual_symm_apply]
    change ⟪gradient (fun y : 𝔼 d => ‖y‖) ξ, v⟫ = _
    rw [hgr]
  have hD : DifferentiableAt ℝ (fderiv ℝ (homExt w)) ξ :=
    ((hw.contDiffAt hopen).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have hDv : fderiv ℝ (conformalField w a) ξ v = fderiv ℝ (fderiv ℝ (homExt w)) ξ v a := by
    have h := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const a ξ)).fderiv
    change fderiv ℝ (fun y => fderiv ℝ (homExt w) y a) ξ v = _
    rw [h]; simp
  rw [hev.fderiv_eq, fderiv_fun_smul hN hZ]
  simp [hξn, hNv, hDv]

/-- `|∇w|²` in the coordinate vectors, for any target space. -/
theorem gradNormSq_homExt_eq_sum_conformalField' (w : (𝔼 d) → F) (ξ : 𝔼 d) :
    gradNormSq (homExt w) ξ = ∑ i, ‖conformalField w (EuclideanSpace.single i 1) ξ‖ ^ 2 := by
  have h := sum_normSq_apply_orthonormalBasis (stdOrthonormalBasis ℝ (𝔼 d))
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (fderiv ℝ (homExt w) ξ)
  simpa only [gradNormSq, conformalField, EuclideanSpace.basisFun_apply] using h

/-- `Δ (homExt X_a) = ∂_a (Δ (homExt w)) + (d - 2) X_a` on the sphere for `X_a = ∂_a (homExt w)`. -/
theorem laplacian_homExt_conformalField_eq {w : (𝔼 d) → F}
    (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) (a : 𝔼 d) {ξ : 𝔼 d} (hξ : ξ ∈ sphere 0 1) :
    Δ (homExt (conformalField w a)) ξ
      = fderiv ℝ (Δ (homExt w)) ξ a + ((d : ℝ) - 2) • conformalField w a ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hopen : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ0
  have hC : ContDiffAt ℝ ∞ (homExt w) ξ := hw.contDiffAt hopen
  have hZ : ContDiffAt ℝ ∞ (conformalField w a) ξ :=
    (contDiffOn_conformalField hw a).contDiffAt hopen
  have hev : homExt (conformalField w a) =ᶠ[nhds ξ] fun y => ‖y‖ • conformalField w a y := by
    filter_upwards [hopen] with y hy using homExt_conformalField w a hy
  have hgr : gradient (fun y : 𝔼 d => ‖y‖) ξ = ξ := by
    have h := gradient_comp_norm (E := 𝔼 d) (fun r => r) hξ0 differentiableAt_id
    simpa [hξn] using h
  rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
    laplacian_fun_smul (contDiffAt_norm ℝ hξ0) (hZ.of_le (by norm_cast)), laplacian_norm hξ0, hgr,
    fderiv_conformalField_apply_self hw a hξ0, hξn]
  have hΔZ : Δ (conformalField w a) ξ = fderiv ℝ (Δ (homExt w)) ξ a :=
    laplacian_fderiv_apply (hC.of_le (by norm_cast)) a
  rw [hΔZ]
  simp only [finrank_euclideanSpace_fin, div_one, one_smul]
  push_cast
  module

/-- The Laplacian of a smooth function is smooth. -/
theorem contDiffOn_laplacian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → F} {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ (Δ f) s := by
  have heq : Δ f = fun x => ∑ i, fderiv ℝ (fderiv ℝ f) x (stdOrthonormalBasis ℝ E i)
      (stdOrthonormalBasis ℝ E i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    funext x
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_two_apply]
    simp
  rw [heq]
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) s :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hf).2
  have hDDf : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) s :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hs).mp hDf).2
  exact ContDiffOn.sum fun i _ => (hDDf.clm_apply contDiffOn_const).clm_apply contDiffOn_const

/-- The product rule for the extension of `φ Y`. -/
theorem fderiv_homExt_smul_field {φ : (𝔼 d) → ℝ} {Y : (𝔼 d) → F}
    (hφ : ContDiffOn ℝ ∞ (homExt φ) {0}ᶜ) (hY : ContDiffOn ℝ ∞ (homExt Y) {0}ᶜ)
    {ξ : 𝔼 d} (hξ0 : ξ ≠ 0) (v : 𝔼 d) :
    fderiv ℝ (homExt (fun ζ => φ ζ • Y ζ)) ξ v
      = (fderiv ℝ (homExt φ) ξ v) • homExt Y ξ + homExt φ ξ • fderiv ℝ (homExt Y) ξ v := by
  have hfun : homExt (fun ζ => φ ζ • Y ζ) = fun x => homExt φ x • homExt Y x := rfl
  rw [hfun]
  have hmem : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds (by simpa using hξ0)
  have hφd : DifferentiableAt ℝ (homExt φ) ξ := (hφ.contDiffAt hmem).differentiableAt (by simp)
  have hYd : DifferentiableAt ℝ (homExt Y) ξ := (hY.contDiffAt hmem).differentiableAt (by simp)
  rw [fderiv_fun_smul hφd hYd, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, add_comm]

/-- On the sphere the extension of `∂_a (homExt w)` has the same value. -/
theorem homExt_conformalField_sphere (w : (𝔼 d) → F) (a : 𝔼 d) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere 0 1) : homExt (conformalField w a) ξ = conformalField w a ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  rw [homExt_conformalField w a hξ0, hξn, one_smul]

/-- The coordinates of `ξ` as inner products. -/
theorem inner_single_coord (ξ : 𝔼 d) (a : Fin (d + 1)) :
    (⟪ξ, EuclideanSpace.single a 1⟫ : ℝ) = ξ a := by
  rw [EuclideanSpace.inner_single_right]; simp

/-- `∑ ξ_a² = |ξ|²`. -/
theorem sum_coord_sq (ξ : 𝔼 d) : ∑ a, ξ a ^ 2 = ‖ξ‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun a _ => by simp [sq]

/-- `ξ = ∑ ξ_a e_a`. -/
theorem sum_single_eq (ξ : 𝔼 d) : ∑ a, ξ a • (EuclideanSpace.single a 1 : 𝔼 d) = ξ := by
  have h := (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).sum_repr ξ
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h

/-- `∑ ξ_a ∂_a (homExt w)` is the radial derivative. -/
theorem sum_coord_smul_conformalField (w : (𝔼 d) → F) (ξ : 𝔼 d) :
    ∑ a, ξ a • conformalField w (EuclideanSpace.single a 1) ξ = fderiv ℝ (homExt w) ξ ξ := by
  have key : ∑ a, ξ a • conformalField w (EuclideanSpace.single a 1) ξ
      = fderiv ℝ (homExt w) ξ (∑ a, ξ a • (EuclideanSpace.single a 1 : 𝔼 d)) := by
    rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl
  rw [key, sum_single_eq]

/-- The derivative of `∂_a (homExt w)` is a second derivative. -/
theorem fderiv_conformalField_eq_snd {w : (𝔼 d) → F}
    (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) (a v : 𝔼 d) {ξ : 𝔼 d} (hξ0 : ξ ≠ 0) :
    fderiv ℝ (conformalField w a) ξ v = fderiv ℝ (fderiv ℝ (homExt w)) ξ v a := by
  have hmem : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds (by simpa using hξ0)
  have hD : DifferentiableAt ℝ (fderiv ℝ (homExt w)) ξ :=
    ((hw.contDiffAt hmem).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
  have h := (hD.hasFDerivAt.clm_apply (hasFDerivAt_const a ξ)).fderiv
  change fderiv ℝ (fun y => fderiv ℝ (homExt w) y a) ξ v = _
  rw [h]; simp

/-- The second derivative in a radial direction, by homogeneity of the first one. -/
theorem hessian_apply_self {w : (𝔼 d) → F}
    (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) {ξ : 𝔼 d} (hξ0 : ξ ≠ 0) (v : 𝔼 d) :
    fderiv ℝ (fderiv ℝ (homExt w)) ξ ξ v = -conformalField w v ξ := by
  rw [← fderiv_conformalField_eq_snd hw v ξ hξ0, fderiv_conformalField_apply_self hw v hξ0]

/-- Symmetry of the second derivative. -/
theorem hessian_symm {w : (𝔼 d) → F} (hw : ContDiffOn ℝ ∞ (homExt w) {0}ᶜ) {ξ : 𝔼 d}
    (hξ0 : ξ ≠ 0) (v v' : 𝔼 d) :
    fderiv ℝ (fderiv ℝ (homExt w)) ξ v v' = fderiv ℝ (fderiv ℝ (homExt w)) ξ v' v :=
  ((hw.contDiffAt (isOpen_compl_singleton.mem_nhds (by simpa using hξ0))).isSymmSndFDerivAt
    (by simp)).eq v v'

/-- `∑_a ξ_a ∂_a ∂_v Ψ = -∂_v Ψ`. -/
theorem sum_coord_hessian (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) {ξ : 𝔼 d}
    (hξ0 : ξ ≠ 0) (v : 𝔼 d) :
    ∑ a, ξ a * fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1) v
      = -conformalField ψ v ξ := by
  have key : fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (∑ a, ξ a • (EuclideanSpace.single a 1 : 𝔼 d)) v
      = ∑ a, ξ a * fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1) v := by
    rw [map_sum, sum_apply]
    exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_apply, smul_eq_mul]
  rw [← key, sum_single_eq, hessian_apply_self hψ hξ0 v]

/-- `∑_i ξ_i ∂_a ∂_i Ψ = -∂_a Ψ`. -/
theorem sum_coord_hessian_snd (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) {ξ : 𝔼 d}
    (hξ0 : ξ ≠ 0) (a : Fin (d + 1)) :
    ∑ i, ξ i * fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1)
        (EuclideanSpace.single i 1)
      = -conformalField ψ (EuclideanSpace.single a 1) ξ := by
  rw [show (fun i => ξ i * fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single a 1)
        (EuclideanSpace.single i 1))
      = (fun i => ξ i * fderiv ℝ (fderiv ℝ (homExt ψ)) ξ (EuclideanSpace.single i 1)
        (EuclideanSpace.single a 1)) from funext fun i => by
    rw [hessian_symm hψ hξ0 (EuclideanSpace.single a 1) (EuclideanSpace.single i 1)]]
  exact sum_coord_hessian hψ hξ0 (EuclideanSpace.single a 1)

/-- The derivative of `homExt (ΔΨ)`, where `ΔΨ` is degree `-2` homogeneous. -/
theorem fderiv_homExt_laplacian (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere 0 1) (v : 𝔼 d) :
    fderiv ℝ (homExt (Δ (homExt ψ))) ξ v
      = fderiv ℝ (Δ (homExt ψ)) ξ v + 2 * ⟪ξ, v⟫ * Δ (homExt ψ) ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  have hmem : ({0}ᶜ : Set (𝔼 d)) ∈ nhds ξ := isOpen_compl_singleton.mem_nhds hξ0
  have hL : ContDiffOn ℝ ∞ (Δ (homExt ψ)) {0}ᶜ := contDiffOn_laplacian hψ isOpen_compl_singleton
  have hEq : homExt (Δ (homExt ψ)) =ᶠ[nhds ξ] fun x => ‖x‖ ^ 2 • Δ (homExt ψ) x := by
    filter_upwards [hmem] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    have hxpos : (0 : ℝ) < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx0)
    change Δ (homExt ψ) (‖x‖⁻¹ • x) = ‖x‖ ^ 2 • Δ (homExt ψ) x
    rw [laplacian_homExt_smul hψ hxpos hx0, inv_pow, inv_inv]
  rw [hEq.fderiv_eq]
  have hφ : DifferentiableAt ℝ (fun x : 𝔼 d => ‖x‖ ^ 2) ξ :=
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.differentiableAt
  have hLd : DifferentiableAt ℝ (Δ (homExt ψ)) ξ := (hL.contDiffAt hmem).differentiableAt (by simp)
  rw [fderiv_fun_smul hφ hLd]
  have hns : fderiv ℝ (fun x : 𝔼 d => ‖x‖ ^ 2) ξ = 2 • innerSL ℝ ξ :=
    (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.fderiv
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hns, innerSL_apply_apply,
    smul_eq_mul, hξn]
  ring

/-- `⟨∇ψ, ∇(ΔΨ)⟩ = ∑_i X_i ∂_i(ΔΨ)` on the sphere. -/
theorem gradInner_homExt_laplacian (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere 0 1) :
    gradInner (homExt ψ) (homExt (Δ (homExt ψ))) ξ
      = ∑ i, conformalField ψ (EuclideanSpace.single i 1) ξ
          * fderiv ℝ (Δ (homExt ψ)) ξ (EuclideanSpace.single i 1) := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by rintro rfl; simp at hξn
  rw [gradInner, sum_inner_apply_orthonormalBasis (stdOrthonormalBasis ℝ (𝔼 d))
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (fderiv ℝ (homExt ψ) ξ)
    (fderiv ℝ (homExt (Δ (homExt ψ))) ξ)]
  have hterm : ∀ i, (⟪fderiv ℝ (homExt ψ) ξ (EuclideanSpace.basisFun (Fin (d + 1)) ℝ i),
        fderiv ℝ (homExt (Δ (homExt ψ))) ξ (EuclideanSpace.basisFun (Fin (d + 1)) ℝ i)⟫ : ℝ)
      = conformalField ψ (EuclideanSpace.single i 1) ξ
          * fderiv ℝ (Δ (homExt ψ)) ξ (EuclideanSpace.single i 1)
        + conformalField ψ (EuclideanSpace.single i 1) ξ
          * (2 * ⟪ξ, EuclideanSpace.single i 1⟫ * Δ (homExt ψ) ξ) := fun i => by
    rw [EuclideanSpace.basisFun_apply, fderiv_homExt_laplacian hψ hξ (EuclideanSpace.single i 1)]
    simp only [RCLike.inner_apply, conj_trivial, conformalField]
    ring
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]
  have h0 : (∑ i, conformalField ψ (EuclideanSpace.single i 1) ξ
      * (2 * ⟪ξ, EuclideanSpace.single i 1⟫ * Δ (homExt ψ) ξ)) = 0 := by
    rw [show (fun i => conformalField ψ (EuclideanSpace.single i 1) ξ
        * (2 * ⟪ξ, EuclideanSpace.single i 1⟫ * Δ (homExt ψ) ξ))
      = (fun i => (2 * Δ (homExt ψ) ξ) * (ξ i * conformalField ψ (EuclideanSpace.single i 1) ξ))
        from funext fun i => by rw [inner_single_coord]; ring]
    have hX0 : ∑ i, ξ i * conformalField ψ (EuclideanSpace.single i 1) ξ = 0 := by
      have h := sum_coord_smul_conformalField ψ ξ
      rw [fderiv_homExt_apply_self_eq_zero hψ hξ0] at h
      simpa only [smul_eq_mul] using h
    rw [← Finset.mul_sum, hX0, mul_zero]
  rw [h0, add_zero]

end HarmonicMap
