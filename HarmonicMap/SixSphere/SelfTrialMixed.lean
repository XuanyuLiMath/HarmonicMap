module

public import HarmonicMap.Link.ColumnForms
import HarmonicMap.Link.HomExtHessian
import HarmonicMap.Sphere.FirstMoment
import Mathlib.Tactic.Ring

/-!
# Mixed pairing of the trial field with the axial column

III.2A.4, `main.tex` lines 10791–10806. Orthogonality removes the
ordinary vector pairing. The scalar Jacobi operator on a linear
height column and integration by parts on the sphere then isolate
the weighted current.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem trial_mixed_linear {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a b : 𝔼)
    {v : 𝔼 → 𝔼} (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (ho : ∀ x, ⟪v x, b⟫ = 0) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let Z := fun x => z x • b
    reducedBilin (d := 6) 6 (hShift 6) u v 0 Z 0 =
      5 * ∫ ξ, ⟪u ξ, v ξ⟫ * (12.25 * z ξ * ⟪u ξ, b⟫ -
        2 * ⟪conformalField u a ξ, b⟫) ∂μ := by
  intro z Z
  let L := (innerSL ℝ a).smulRight b
  have hL (x : 𝔼) : L x = z x • b := by
    simp only [L, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, z, real_inner_comm a]
  have ho' (x : 𝔼) : ⟪L x, v x⟫ = 0 := by
    rw [hL, real_inner_smul_left, real_inner_comm, ho, mul_zero]
  have hc := contDiffOn_homExt_clm (d := 6) L
  have hg : (∫ ξ, gradInner (homExt L) (homExt v) ξ ∂μ) = 0 := by
    rw [sphere_green_identity 6 L v hc hv]
    have he (ξ : 𝕊) : ⟪Δ (homExt L) ξ, v ξ⟫ = 0 := by
      rw [laplacian_homExt_linear L ξ ξ.2, real_inner_smul_left, ho', mul_zero]
    simp only [he, integral_zero, neg_zero]
  have hsum (x : 𝔼) : (∑ i, ⟪conformalField u (EuclideanSpace.single i 1) x,
      L (EuclideanSpace.single i 1)⟫) = ⟪conformalField u a x, b⟫ := by
    have hs := congrArg (fderiv ℝ (homExt u) x) (sum_single_eq (d := 6) a)
    rw [map_sum] at hs
    have hi (i : Fin 7) : L (EuclideanSpace.single i 1) = a i • b := by
      rw [show L (EuclideanSpace.single i 1) = (innerSL ℝ a (EuclideanSpace.single i 1)) • b
        from rfl, innerSL_apply_apply, inner_single_coord (d := 6)]
    simpa only [hi, real_inner_smul_right, conformalField, map_smul, sum_inner,
      real_inner_smul_left] using congrArg (fun w => (⟪w, b⟫ : ℝ)) hs
  have hψ : ContDiffOn ℝ ∞ (homExt fun x => (⟪u x, v x⟫ : ℝ)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ hv
  rw [show Z = fun x => L x from (funext hL).symm, reducedBilin_comm,
    reducedBilin_eq hu hharm 6 (hShift 6) hc hv 0 0]
  simp only [ho', mul_zero, add_zero, hg, zero_add,
    scalarJacobiBilin_inner_clm hu hharm (hShift 6) L hψ, hsum]
  have hz : ∀ (g : 𝔼 → 𝔼) (x : 𝔼), currentPairing (d := 6) u g 0 x = 0 := by
    intros
    simp [currentPairing]
  simp only [hz, integral_zero, add_zero, mul_zero, map_zero, zero_apply,
    show ∀ x, conformalField u 0 x = 0 from fun x => map_zero (fderiv ℝ (homExt u) x),
    inner_zero_left, Finset.sum_const_zero, show (6 : ℝ) - 1 = 5 by norm_num]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [hL, real_inner_smul_right, show ((6 : ℕ) : ℝ) + hShift 6 = 12.25 by
    norm_num [hShift], mul_assoc (12.25 : ℝ)]

private theorem trial_mixed_product {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (a b : 𝔼) (ha : ‖a‖ = 1) (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0)
    (b₀ : ℝ) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let k := fun x => 1 + b₀ * z x ^ 2
    let τ := fun x => (⟪u x, T x⟫ : ℝ)
    let y := fun x => (⟪u x, b⟫ : ℝ)
    let F := fun x => conformalField u a x
    let J := fun x => τ x * ⟪F x, b⟫ - y x * ⟪F x, T x⟫
    let v := fun x => k x • T x
    let g := fun x => k x * τ x * y x
    ⟪u ξ, v ξ⟫ * (12.25 * z ξ * y ξ - 2 * ⟪F ξ, b⟫) =
      z ξ * (5.25 * k ξ + 2 * b₀ * (1 - z ξ ^ 2)) * τ ξ * y ξ - k ξ * J ξ -
        (fderiv ℝ (homExt g) ξ a - 6 * (z ξ * g ξ)) := by
  intro z k τ y F J v g
  have hz : ContDiffOn ℝ ∞ z {0}ᶜ := (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have dz := hasFDerivAt_homExt_sphere (d := 6) (contDiffOn_homExt_of_contDiffOn hz) hξ
  have du := hasFDerivAt_homExt_sphere hu.contDiffOn hξ
  have dT := hasFDerivAt_homExt_sphere (contDiffOn_homExt_clm (d := 6) T) hξ
  have dτ := du.inner ℝ dT
  have dy := du.inner ℝ (hasFDerivAt_const b ξ)
  have hz' : fderiv ℝ (homExt z) ξ a = 1 - z ξ ^ 2 := by
    have he : (fun x : 𝔼 => innerSL ℝ a x) = z := by
      funext x
      rw [innerSL_apply_apply, real_inner_comm]
    have h := conformalField_clm (d := 6) (innerSL ℝ a) a hξ
    rw [conformalField, he, innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      ha, one_pow, smul_eq_mul, real_inner_comm ξ a] at h
    simpa only [z, pow_two] using h
  have hT' : fderiv ℝ (homExt fun x => T x) ξ a = 0 - z ξ • T ξ := by
    simpa only [conformalField, hT, z] using conformalField_clm (d := 6) T a hξ
  have dk := (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) ξ).add
    ((hasFDerivAt_const (𝕜 := ℝ) b₀ ξ).mul (dz.mul dz))
  let g' := fun x => (1 + b₀ * (z x * z x)) * τ x * y x
  have dg : HasFDerivAt (homExt g') _ ξ := (dk.mul dτ).mul dy
  rw [show homExt g = homExt g' by simp only [g, g', k, pow_two], dg.fderiv]
  simp only [Pi.mul_apply, Pi.add_apply, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    zero_apply, homExt_apply_sphere (d := 6) _ hξ, hz', hT', inner_sub_right,
    inner_zero_right, real_inner_smul_right, v, J, F, g, k, τ, y, conformalField,
    mem_sphere_zero_iff_norm.mp hξ, inv_one, one_smul]
  ring

/-- The mixed trial pairing as a height integral minus the weighted current. -/
theorem self_trial_mixed {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a b : 𝔼) (ha : ‖a‖ = 1)
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0) (ho : ∀ ξ, ⟪T ξ, b⟫ = 0) (b₀ : ℝ) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let k := fun x => 1 + b₀ * z x ^ 2
    let τ := fun x => (⟪u x, T x⟫ : ℝ)
    let y := fun x => (⟪u x, b⟫ : ℝ)
    let F := fun x => conformalField u a x
    let J := fun x => τ x * ⟪F x, b⟫ - y x * ⟪F x, T x⟫
    let v := fun x => k x • T x
    let Z := fun x => z x • b
    reducedBilin (d := 6) 6 (hShift 6) u v 0 Z 0 =
      5 * (∫ ξ, z ξ * (5.25 * k ξ + 2 * b₀ * (1 - z ξ ^ 2)) * τ ξ * y ξ ∂μ) -
        5 * (∫ ξ, k ξ * J ξ ∂μ) := by
  intro z k τ y F J v Z
  let g := fun x => k x * τ x * y x
  let A := fun x => z x * (5.25 * k x + 2 * b₀ * (1 - z x ^ 2)) * τ x * y x
  have hz : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have hk : ContDiffOn ℝ ∞ (homExt k) {0}ᶜ :=
    contDiffOn_const.add (contDiffOn_const.mul (hz.pow 2))
  have hL := contDiffOn_homExt_clm (d := 6) T
  have hτ : ContDiffOn ℝ ∞ (homExt τ) {0}ᶜ := hu.contDiffOn.inner ℝ hL
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := (hk.mul hτ).mul hy
  have hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ := hk.smul hL
  have hvb (x : 𝔼) : ⟪v x, b⟫ = 0 := by
    unfold v
    rw [real_inner_smul_left, ho, mul_zero]
  have cz := continuous_sphere_restrict hz.continuousOn
  have ck := continuous_sphere_restrict hk.continuousOn
  have cτ := continuous_sphere_restrict hτ.continuousOn
  have cy := continuous_sphere_restrict hy.continuousOn
  have cF : Continuous fun ξ : 𝕊 => F ξ :=
    (contDiffOn_conformalField hu.contDiffOn a).continuousOn.comp_continuous
      continuous_subtype_val (fun ξ => ne_zero_of_mem_unit_sphere ξ)
  have iA : Integrable (fun ξ : 𝕊 => A ξ) μ :=
    integrable_sphere_of_continuous 6 _
      (((cz.mul ((continuous_const.mul ck).add
        (continuous_const.mul (continuous_const.sub (cz.pow 2))))).mul cτ).mul cy)
  have iJ : Integrable (fun ξ : 𝕊 => k ξ * J ξ) μ :=
    integrable_sphere_of_continuous 6 _ (ck.mul ((cτ.mul (cF.inner continuous_const)).sub
      (cy.mul (cF.inner (T.continuous.comp continuous_subtype_val)))))
  have iD : Integrable (fun ξ : 𝕊 => fderiv ℝ (homExt g) ξ a) μ :=
    integrable_sphere_of_continuousOn 6 _
      ((hg.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply
        continuousOn_const)
  have ig : Integrable (fun ξ : 𝕊 => z ξ * g ξ) μ :=
    integrable_sphere_of_continuous 6 _ (cz.mul (continuous_sphere_restrict hg.continuousOn))
  have i₁ : Integrable (fun ξ : 𝕊 => A ξ - k ξ * J ξ) μ := iA.sub iJ
  have i₂ : Integrable (fun ξ : 𝕊 => fderiv ℝ (homExt g) ξ a - 6 * (z ξ * g ξ)) μ :=
    iD.sub (ig.const_mul 6)
  have he (ξ : 𝕊) : ⟪u ξ, v ξ⟫ * (12.25 * z ξ * ⟪u ξ, b⟫ -
        2 * ⟪conformalField u a ξ, b⟫) =
      A ξ - k ξ * J ξ - (fderiv ℝ (homExt g) ξ a - 6 * (z ξ * g ξ)) :=
    trial_mixed_product hu a b ha T hT b₀ ξ.2
  have hd : (∫ ξ, fderiv ℝ (homExt g) ξ a ∂μ) = 6 * ∫ ξ, z ξ * g ξ ∂μ := by
    simpa only [Nat.cast_ofNat, z] using sphere_integral_fderiv_homExt_apply (d := 6) hg a
  rw [trial_mixed_linear hu hharm a b hv hvb, integral_congr_ae (Filter.Eventually.of_forall he),
    integral_sub i₁ i₂, integral_sub iA iJ, integral_sub iD (ig.const_mul 6),
    integral_const_mul, hd]
  unfold A
  ring

end HarmonicMap
