module

public import HarmonicMap.Defs.GradInner
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Calculus of degree-0 homogeneous extensions

Facts about `homExt W x = W (‖x‖⁻¹ • x)` used throughout the extrinsic sphere calculus:
agreement with a homogeneous map off the origin, vanishing radial derivative (Euler's identity in
degree 0), and the `r⁻²` scaling of `|∇ homExt W|²`. Stated for general inner product spaces for
reuse in all dimensions.
-/

open scoped ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

/-- A positively degree-0 homogeneous map agrees with its degree-0 extension off the origin. -/
theorem homExt_eqOn_of_homogeneous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {U : E → F}
    (hU : ∀ c : ℝ, 0 < c → ∀ x, U (c • x) = U x) :
    Set.EqOn (homExt U) U ({0}ᶜ : Set E) := by
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
  have hpos : (0 : ℝ) < ‖x‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hx)
  simpa only [homExt] using hU ‖x‖⁻¹ hpos x

/-- The radial derivative of a degree-0 extension vanishes: `D(homExt W)(x) x = 0` for `x ≠ 0`. -/
theorem fderiv_homExt_apply_self_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {W : E → F} (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (homExt W) x x = 0 := by
  -- `homExt W` is differentiable at `x` (the complement of the origin is open).
  have hG : DifferentiableAt ℝ (homExt W) x :=
    (hW.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  -- The radial curve `t ↦ t • x` is the continuous linear map `toSpanSingleton ℝ x`; it has
  -- derivative `x = (toSpanSingleton ℝ x) 1` at `t = 1` and passes through `x = 1 • x`.
  have hcurve : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    have h : HasDerivAt (fun t : ℝ => (ContinuousLinearMap.toSpanSingleton ℝ x) t)
        ((ContinuousLinearMap.toSpanSingleton ℝ x) 1) 1 :=
      (ContinuousLinearMap.toSpanSingleton ℝ x).hasFDerivAt.hasDerivAt
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using h
  -- Chain rule: `(homExt W ∘ (t ↦ t • x))'(1) = D(homExt W)(x) x` (base point `1 • x = x`).
  -- Keep the composition unreduced so `hl` fixes `l = homExt W` rather than unfolding to `W`.
  have hcomp : HasDerivAt (homExt W ∘ fun t : ℝ => t • x) (fderiv ℝ (homExt W) x x) 1 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hG.hasFDerivAt hcurve (one_smul ℝ x).symm
  -- Degree-0 homogeneity makes the composition constant near `1`, so its derivative is `0`.
  have hconst : (homExt W ∘ fun t : ℝ => t • x) =ᶠ[nhds (1 : ℝ)] fun _ => homExt W x := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [Function.comp_apply, homExt]
    congr 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht', smul_smul]
    congr 1
    rw [mul_inv, mul_right_comm, inv_mul_cancel₀ ht'.ne', one_mul]
  have hzero : HasDerivAt (homExt W ∘ fun t : ℝ => t • x) 0 1 :=
    (Filter.EventuallyEq.hasDerivAt_iff hconst).mpr (hasDerivAt_const (1 : ℝ) (homExt W x))
  exact hcomp.unique hzero

-- The frozen interface carries `hW` (smoothness) and `hx` (`x ≠ 0`) for uniformity with the
-- `gradInner`/`laplacian` siblings; the `fderiv_comp_smul` proof below needs neither, since
-- degree-`0` homogeneity forces the `r⁻²` scaling even at junk (non-differentiable) points.
set_option linter.unusedVariables false in
/-- `|∇ homExt W|²(r x) = r⁻² |∇ homExt W|²(x)` for `r > 0`, `x ≠ 0`. -/
theorem gradNormSq_homExt_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {W : E → F} (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set E)) {r : ℝ} (hr : 0 < r) {x : E}
    (hx : x ≠ 0) :
    gradNormSq (homExt W) (r • x) = (r ^ 2)⁻¹ * gradNormSq (homExt W) x := by
  -- `homExt W` is positively degree-0 homogeneous: pre-composing with `r • ·` leaves it unchanged.
  have hhom : (fun y : E => homExt W (r • y)) = homExt W := by
    funext y
    simp only [homExt]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ hr.ne', mul_one]
  -- Degree `-1` scaling of the derivative, from `fderiv_comp_smul` and the homogeneity above.
  have hfd : fderiv ℝ (homExt W) x = r • fderiv ℝ (homExt W) (r • x) := by
    have h := fderiv_comp_smul (𝕜 := ℝ) (f := homExt W) (x := x) r
    rw [hhom] at h
    exact h
  -- Pointwise on each basis vector: `D(r•x) eᵢ = r⁻¹ • D(x) eᵢ`.
  have key : ∀ i, fderiv ℝ (homExt W) (r • x) (stdOrthonormalBasis ℝ E i)
      = r⁻¹ • fderiv ℝ (homExt W) x (stdOrthonormalBasis ℝ E i) := by
    intro i
    have happ : fderiv ℝ (homExt W) x (stdOrthonormalBasis ℝ E i)
        = r • fderiv ℝ (homExt W) (r • x) (stdOrthonormalBasis ℝ E i) := by
      rw [hfd, smul_apply]
    rw [happ, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  -- Sum the `r⁻²` factor out of `gradNormSq`.
  simp only [gradNormSq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key i, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, mul_pow, inv_pow]

/-- The degree-0 extension of a map smooth off the origin is smooth off the origin. -/
theorem contDiffOn_homExt_of_contDiffOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : E → F} (hg : ContDiffOn ℝ ∞ g ({0}ᶜ : Set E)) :
    ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set E) := by
  -- `homExt g = g ∘ (x ↦ ‖x‖⁻¹ • x)`. The normalization is `C^∞` off the origin and maps `{0}ᶜ`
  -- into itself (its image lies on the unit sphere), so the composition is `C^∞` off the origin.
  have hnorm : ContDiffOn ℝ ∞ (fun x : E => ‖x‖⁻¹ • x) ({0}ᶜ : Set E) := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    have hInv : ContDiffAt ℝ ∞ (fun y : E => ‖y‖⁻¹) x :=
      (contDiffAt_norm ℝ hx).inv (norm_pos_iff.mpr hx).ne'
    exact (hInv.smul contDiffAt_id).contDiffWithinAt
  have hmaps : Set.MapsTo (fun x : E => ‖x‖⁻¹ • x) ({0}ᶜ : Set E) ({0}ᶜ : Set E) := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
    intro hcontra
    have h1 : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := norm_smul_inv_norm hx
    rw [hcontra, norm_zero] at h1
    exact zero_ne_one h1
  exact hg.comp hnorm hmaps

/-- `homExt U` is positively homogeneous of degree `0`. -/
theorem homExt_smul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (U : E → F) {r : ℝ} (hr : 0 < r)
    (x : E) : homExt U (r • x) = homExt U x := by
  -- Unfold the normalization and cancel the positive scalar `r`: `‖r • x‖⁻¹ • (r • x) = ‖x‖⁻¹ • x`.
  simp only [homExt]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul, mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one]

-- The frozen interface carries `hf`, `hg` (smoothness) and `hx` (`x ≠ 0`) for uniformity with the
-- siblings; the scaling below needs none of them, since `fderiv_comp_smul` and degree-`0`
-- homogeneity force the derivative's `r⁻¹` scaling even at junk (non-differentiable) points.
set_option linter.unusedVariables false in
/-- `⟨∇ homExt f, ∇ homExt g⟩(r x) = r⁻² ⟨∇ homExt f, ∇ homExt g⟩(x)` for `r > 0`, `x ≠ 0`. -/
theorem gradInner_homExt_homExt_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : E → F} (hf : ContDiffOn ℝ ∞ (homExt f) ({0}ᶜ : Set E))
    (hg : ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set E)) {r : ℝ} (hr : 0 < r) {x : E} (hx : x ≠ 0) :
    gradInner (homExt f) (homExt g) (r • x) = (r ^ 2)⁻¹ * gradInner (homExt f) (homExt g) x := by
  -- Degree `-1` scaling of each derivative (the `key` of `gradNormSq_homExt_smul`, here
  -- parametrized over the map `w` so it applies to both `f` and `g`): `D(homExt w)(r•x) eᵢ =
  -- r⁻¹ • D(homExt w)(x) eᵢ`, from `fderiv_comp_smul` and degree-0 homogeneity.
  have key : ∀ (w : E → F) (i),
      fderiv ℝ (homExt w) (r • x) (stdOrthonormalBasis ℝ E i)
        = r⁻¹ • fderiv ℝ (homExt w) x (stdOrthonormalBasis ℝ E i) := by
    intro w i
    have hhom : (fun y : E => homExt w (r • y)) = homExt w :=
      funext fun y => homExt_smul_eq w hr y
    have hfd : fderiv ℝ (homExt w) x = r • fderiv ℝ (homExt w) (r • x) := by
      have h := fderiv_comp_smul (𝕜 := ℝ) (f := homExt w) (x := x) r
      rw [hhom] at h
      exact h
    have happ : fderiv ℝ (homExt w) x (stdOrthonormalBasis ℝ E i)
        = r • fderiv ℝ (homExt w) (r • x) (stdOrthonormalBasis ℝ E i) := by
      rw [hfd, smul_apply]
    rw [happ, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  -- Pull the `r⁻²` factor out of each polarized summand `⟪r⁻¹ • a, r⁻¹ • b⟫ = (r²)⁻¹ ⟪a, b⟫`.
  simp only [gradInner]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [key f i, key g i, real_inner_smul_left, real_inner_smul_right]
  ring

/-- `Δ (homExt f) (r x) = r⁻² Δ (homExt f) x` for `r > 0`, `x ≠ 0` (degree `-2`). -/
theorem laplacian_homExt_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : E → F} (hf : ContDiffOn ℝ ∞ (homExt f) ({0}ᶜ : Set E)) {r : ℝ} (hr : 0 < r) {x : E}
    (hx : x ≠ 0) : Δ (homExt f) (r • x) = (r ^ 2)⁻¹ • Δ (homExt f) x := by
  set e := stdOrthonormalBasis ℝ E with he
  -- The dilation `L y = r • y` as a continuous linear map.
  set L : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E with hLdef
  have hL : ∀ y : E, L y = r • y := by
    intro y; rw [hLdef, smul_apply, ContinuousLinearMap.id_apply]
  -- Degree-0 homogeneity: pre-composing `homExt f` with `L` leaves it unchanged.
  have hcomp : homExt f ∘ (⇑L) = homExt f := by
    funext y; rw [Function.comp_apply, hL y, homExt_smul_eq f hr y]
  -- `L` preserves the punctured space `{0}ᶜ`.
  have hpre : (⇑L) ⁻¹' ({0}ᶜ : Set E) = ({0}ᶜ : Set E) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, hL, smul_eq_zero,
      hr.ne', false_or]
  have hopen : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have huniq : UniqueDiffOn ℝ ({0}ᶜ : Set E) := hopen.uniqueDiffOn
  have huniq' : UniqueDiffOn ℝ ((⇑L) ⁻¹' ({0}ᶜ : Set E)) := by rw [hpre]; exact huniq
  have hxmem : x ∈ ({0}ᶜ : Set E) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact hx
  have hrx : (r • x) ∈ ({0}ᶜ : Set E) := by
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact smul_ne_zero hr.ne' hx
  -- Change of variables in the second iterated derivative on the open set `{0}ᶜ`.
  have hcr := L.iteratedFDerivWithin_comp_right (f := homExt f) hf huniq huniq'
    (x := x) (by rw [hL]; exact hrx) (i := 2) (by simp)
  rw [hcomp, hpre, hL x] at hcr
  -- Pointwise `r⁻²` scaling of each diagonal entry of the second derivative.
  have key : ∀ i, iteratedFDeriv ℝ 2 (homExt f) (r • x) ![e i, e i]
      = (r ^ 2)⁻¹ • iteratedFDeriv ℝ 2 (homExt f) x ![e i, e i] := by
    intro i
    have happ := DFunLike.congr_fun hcr ![e i, e i]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply] at happ
    rw [show (fun j : Fin 2 => L (![e i, e i] j)) = fun j : Fin 2 => r • ![e i, e i] j from
        funext fun j => hL _] at happ
    rw [ContinuousMultilinearMap.map_smul_univ] at happ
    rw [iteratedFDerivWithin_of_isOpen 2 hopen hxmem,
      iteratedFDerivWithin_of_isOpen 2 hopen hrx] at happ
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at happ
    rw [happ, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hr.ne'), one_smul]
  -- Sum over the orthonormal basis to recover the Laplacian.
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (homExt f) e]
  simp only [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => key i

/-- The restriction to the unit sphere of a field whose degree-0 extension is continuous off the
origin is continuous (on the sphere subtype). -/
theorem continuous_sphere_restrict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {u : E → F} (hu : ContinuousOn (homExt u) ({0}ᶜ : Set E)) :
    Continuous (fun ξ : Metric.sphere (0 : E) 1 => u (ξ : E)) := by
  -- Every point of the unit sphere lies off the origin.
  have hmem : ∀ ξ : Metric.sphere (0 : E) 1, (ξ : E) ∈ ({0}ᶜ : Set E) := by
    intro ξ
    have hnorm : ‖(ξ : E)‖ = 1 := norm_eq_of_mem_sphere ξ
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    intro h
    rw [h, norm_zero] at hnorm
    exact one_ne_zero hnorm.symm
  -- `homExt u` restricted along the (continuous) inclusion of the sphere is continuous.
  have hcont : Continuous (fun ξ : Metric.sphere (0 : E) 1 => homExt u (ξ : E)) :=
    hu.comp_continuous continuous_subtype_val hmem
  -- On the sphere `‖ξ‖ = 1`, so `homExt u ξ = u (1⁻¹ • ξ) = u ξ`.
  have heq : (fun ξ : Metric.sphere (0 : E) 1 => u (ξ : E))
      = fun ξ : Metric.sphere (0 : E) 1 => homExt u (ξ : E) := by
    funext ξ
    have hnorm : ‖(ξ : E)‖ = 1 := norm_eq_of_mem_sphere ξ
    simp only [homExt, hnorm, inv_one, one_smul]
  rw [heq]
  exact hcont

/-- For a degree-0 homogeneous `U`, `|∇U|² = |∇ homExt U|²` off the origin. -/
theorem gradNormSq_eqOn_homExt_of_homogeneous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {U : E → F} (hU : ∀ c : ℝ, 0 < c → ∀ x, U (c • x) = U x) :
    Set.EqOn (gradNormSq U) (gradNormSq (homExt U)) ({0}ᶜ : Set E) := by
  intro x hx
  -- `homExt U` agrees with `U` on the open set `{0}ᶜ ∋ x`, hence eventually near `x`, so their
  -- Fréchet derivatives at `x` coincide; `gradNormSq` depends only on that derivative.
  have heqon : Set.EqOn (homExt U) U ({0}ᶜ : Set E) := homExt_eqOn_of_homogeneous hU
  have hfd : fderiv ℝ (homExt U) x = fderiv ℝ U x :=
    (heqon.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hx)).fderiv_eq
  simp only [gradNormSq, hfd]

/-- The degree-0 extension of a map continuous off the origin is continuous off the origin. -/
theorem continuousOn_homExt_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {φ : E → F} (hφ : ContinuousOn φ ({0}ᶜ : Set E)) :
    ContinuousOn (homExt φ) ({0}ᶜ : Set E) := by
  -- `homExt φ = φ ∘ (x ↦ ‖x‖⁻¹ • x)`. The normalization is continuous off the origin and maps
  -- `{0}ᶜ` into itself (its image lies on the unit sphere), so the composition is continuous.
  have hnorm : ContinuousOn (fun x : E => ‖x‖⁻¹ • x) ({0}ᶜ : Set E) := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx
    have hInv : ContinuousAt (fun y : E => ‖y‖⁻¹) x :=
      continuous_norm.continuousAt.inv₀ (norm_pos_iff.mpr hx).ne'
    exact (hInv.smul continuousAt_id).continuousWithinAt
  have hmaps : Set.MapsTo (fun x : E => ‖x‖⁻¹ • x) ({0}ᶜ : Set E) ({0}ᶜ : Set E) := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx ⊢
    intro hcontra
    have h1 : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := norm_smul_inv_norm hx
    rw [hcontra, norm_zero] at h1
    exact zero_ne_one h1
  exact hφ.comp hnorm hmaps

/-- Composing with a continuous linear map preserves smoothness of the degree-0 extension. -/
theorem contDiffOn_homExt_CLM_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] (K : F →L[ℝ] G) {u : E → F}
    (hu : ContDiffOn ℝ ∞ (homExt u) ({0}ᶜ : Set E)) :
    ContDiffOn ℝ ∞ (homExt (fun ζ => K (u ζ))) ({0}ᶜ : Set E) := by
  -- `homExt (K ∘ u) = K ∘ homExt u` definitionally; `K` (a CLM) is `C^∞` and `homExt u` is
  -- `C^∞` off `0`, so the composition is `C^∞` off `0`.
  exact K.contDiff.fun_comp_contDiffOn hu

end HarmonicMap
