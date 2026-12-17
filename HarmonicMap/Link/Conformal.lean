module

public import HarmonicMap.Defs.JacobiBilin
public import HarmonicMap.Defs.LinkTestField
public import HarmonicMap.Calculus.ConformalField
public import HarmonicMap.Calculus.GradInner
public import HarmonicMap.Calculus.Harmonic
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Link.JacobiForm
public import HarmonicMap.Link.EqAll

/-!
# The conformal fields along a harmonic link: `eq:conformal`

`main.tex` `lem:pairs`, lines 374–375 and 390–397. For a smooth harmonic link `u : S^d → S^k` the
fields `Z_a = D(homExt u)(·) a` are tangent along `u` and satisfy the linearized equation
`-ΔZ_a - |∇u|² Z_a = -(d - 2) Z_a` up to a multiple of `u`. Hence
`H_h(Z_a, V) = (h - d + 2) ∫ Z_a · V` for every tangent `V` and every shift `h`, and for `d ≠ 2`
`H_h(Z_a, W_b) = (h - d + 2) d / (d + 1) ⟨A a, b⟩` with `A = firstHarmonic u`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d k : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}

/-- `Z_a` is tangent: `u · Z_a = 0` on the sphere, since `|u| = 1` there. -/
theorem inner_conformalField_eq_zero (hu : IsSmoothLink d k u)
    (a : EuclideanSpace ℝ (Fin (d + 1))) {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ⟪u ξ, conformalField u a ξ⟫ = 0 := by
  have hξnorm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := fun h => by simp [h] at hξnorm
  have hξmem : ξ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by simpa using hξ0
  -- `homExt u` is differentiable at `ξ` and unit-normed off the origin.
  have hUdiff : DifferentiableAt ℝ (homExt u) ξ :=
    (hu.contDiffOn.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds hξmem)
  have hUnorm : ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ≠ 0 → ‖homExt u x‖ = 1 := by
    intro x hx
    have hmem : (‖x‖⁻¹ : ℝ) • x ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (𝕜 := ℝ) hx
    have hu1 := hu.mapsTo_sphere _ hmem
    rw [mem_sphere_zero_iff_norm] at hu1
    simpa only [homExt] using hu1
  have hUξ : homExt u ξ = u ξ := by simp only [homExt, hξnorm, inv_one, one_smul]
  -- `|homExt u|² = 1` near `ξ`, so differentiating kills the pairing of `homExt u` with its own
  -- derivative in every direction; `Z_a ξ = D(homExt u)(ξ) a` and `homExt u ξ = u ξ` finish it.
  have hNconst : (fun x => (⟪homExt u x, homExt u x⟫ : ℝ)) =ᶠ[nhds ξ] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hξmem] with x hx
    have hx0 : x ≠ 0 := by simpa using hx
    rw [real_inner_self_eq_norm_sq, hUnorm x hx0]; norm_num
  have hfd0 : fderiv ℝ (fun x => (⟪homExt u x, homExt u x⟫ : ℝ)) ξ a = 0 := by
    rw [hNconst.fderiv_eq]; simp
  have hortho : (⟪homExt u ξ, fderiv ℝ (homExt u) ξ a⟫ : ℝ) = 0 := by
    have h := fderiv_inner_apply (𝕜 := ℝ) (f := homExt u) (g := homExt u) hUdiff hUdiff a
    rw [hfd0, real_inner_comm (homExt u ξ) (fderiv ℝ (homExt u) ξ a)] at h
    linarith
  simp only [conformalField]
  rw [← hUξ]
  exact hortho

/-- The fields `Z_a` are admissible link variations: smooth and perpendicular to `u`. -/
theorem conformalField_isLinkVariation (hu : IsSmoothLink d k u)
    (a : EuclideanSpace ℝ (Fin (d + 1))) : IsLinkVariation u (conformalField u a) := by
  exact ⟨contDiffOn_homExt_of_contDiffOn (contDiffOn_conformalField hu.contDiffOn a),
    fun _ hξ => inner_conformalField_eq_zero hu a hξ⟩

/-- The linearized equation of `Z_a` on the sphere:
`ΔZ_a = (d - 2 - |∇u|²) Z_a - (∂_a |∇U|²) u`, where `U = homExt u`. -/
theorem laplacian_homExt_conformalField (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a : EuclideanSpace ℝ (Fin (d + 1)))
    {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    Δ (homExt (conformalField u a)) ξ
      = ((d : ℝ) - 2 - gradNormSq (homExt u) ξ) • conformalField u a ξ
        - (fderiv ℝ (gradNormSq (homExt u)) ξ a) • u ξ := by
  have hξn : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp at hξn
  have hopen : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∈ nhds ξ :=
    isOpen_compl_singleton.mem_nhds hξ0
  have hC : ContDiffAt ℝ ∞ (homExt u) ξ := hu.contDiffOn.contDiffAt hopen
  have hZ : ContDiffAt ℝ ∞ (conformalField u a) ξ :=
    (contDiffOn_conformalField hu.contDiffOn a).contDiffAt hopen
  -- `homExt Z_a = |x| Z_a` near `ξ`, then the product rule.
  have hev : homExt (conformalField u a) =ᶠ[nhds ξ] fun y => ‖y‖ • conformalField u a y := by
    filter_upwards [hopen] with y hy using homExt_conformalField u a hy
  have hgr : gradient (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖y‖) ξ = ξ := by
    have h := gradient_comp_norm (E := EuclideanSpace ℝ (Fin (d + 1))) (fun r => r) hξ0
      differentiableAt_id
    simpa [hξn] using h
  rw [(InnerProductSpace.laplacian_congr_nhds hev).self_of_nhds,
    laplacian_fun_smul (contDiffAt_norm ℝ hξ0) (hZ.of_le (by norm_cast)), laplacian_norm hξ0, hgr,
    fderiv_conformalField_apply_self hu.contDiffOn a hξ0, hξn]
  -- `ΔZ_a = ∂_a ΔU` and `ΔU = -|∇U|² U` near `ξ`.
  have hΔZ : Δ (conformalField u a) ξ = fderiv ℝ (Δ (homExt u)) ξ a :=
    laplacian_fderiv_apply (hC.of_le (by norm_cast)) a
  have hharm' := isHarmonicMapOn_homExt_compl_zero hu.contDiffOn hharm
  have hΔ : Δ (homExt u) =ᶠ[nhds ξ] fun y => -(gradNormSq (homExt u) y • homExt u y) := by
    filter_upwards [hopen] with y hy using eq_neg_of_add_eq_zero_left (hharm' y hy)
  have hG : DifferentiableAt ℝ (gradNormSq (homExt u)) ξ :=
    ((contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton).contDiffAt
      hopen).differentiableAt (by simp)
  have hU : DifferentiableAt ℝ (homExt u) ξ := hC.differentiableAt (by simp)
  have huξ : homExt u ξ = u ξ := by simp [homExt, hξn]
  rw [hΔZ, hΔ.fderiv_eq, fderiv_fun_neg, fderiv_fun_smul hG hU]
  simp only [conformalField, huξ, neg_apply, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, finrank_euclideanSpace_fin]
  push_cast
  module

/-- `eq:conformal`, first identity, for an arbitrary shift `h`:
`H_h(Z_a, V) = (h - d + 2) ∫ Z_a · V` for every tangent field `V`. -/
theorem shiftedJacobiBilin_conformalField (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ)
    (a : EuclideanSpace ℝ (Fin (d + 1)))
    {V : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hV : IsLinkVariation u V) :
    shiftedJacobiBilin h u (conformalField u a) V
      = (h - d + 2) * ∫ ξ, ⟪conformalField u a ξ, V ξ⟫
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hZ := (conformalField_isLinkVariation hu a).1
  have hgreen := sphere_green_identity d (conformalField u a) V hZ hV.1
  have hne : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (ξ : EuclideanSpace ℝ (Fin (d + 1))) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  have hcZ : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      conformalField u a ξ := continuous_sphere_restrict hZ.continuousOn
  have hcV : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => V ξ :=
    continuous_sphere_restrict hV.1.continuousOn
  have hcG : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt u) ξ :=
    (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton).continuousOn.comp_continuous
      continuous_subtype_val hne
  have hcI : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradInner (homExt (conformalField u a)) (homExt V) ξ :=
    (continuousOn_gradInner hZ hV.1 isOpen_compl_singleton).comp_continuous
      continuous_subtype_val hne
  have hcΔ : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      Δ (homExt (conformalField u a)) ξ :=
    (continuousOn_laplacian_of_contDiffOn hZ isOpen_compl_singleton).comp_continuous
      continuous_subtype_val hne
  have hi1 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradInner (homExt (conformalField u a)) (homExt V) ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := integrable_sphere_of_continuous d _ hcI
  have hi2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (h - gradNormSq (homExt u) ξ) * ⟪conformalField u a ξ, V ξ⟫)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ ((continuous_const.sub hcG).mul (hcZ.inner (𝕜 := ℝ) hcV))
  have hi3 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      -(⟪Δ (homExt (conformalField u a)) (ξ : EuclideanSpace ℝ (Fin (d + 1))), V ξ⟫ : ℝ))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hcΔ.inner (𝕜 := ℝ) hcV).neg
  unfold shiftedJacobiBilin
  rw [integral_add hi1 hi2, hgreen, ← integral_neg, ← integral_add hi3 hi2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  simp only [laplacian_homExt_conformalField hu hharm a ξ.2, inner_sub_left,
    real_inner_smul_left, hV.2 ξ ξ.2]
  ring

/-- `∫ Z_a · b = d / (d + 1) ⟨A a, b⟩` with `A = firstHarmonic u`. -/
theorem integral_inner_conformalField (hu : IsSmoothLink d k u)
    (a : EuclideanSpace ℝ (Fin (d + 1))) (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, ⟪conformalField u a ξ, b⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (d : ℝ) / (d + 1) * ⟪firstHarmonic u a, b⟫ := by
  have hg : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    hu.contDiffOn.inner ℝ contDiffOn_const
  have h1 := sphere_integral_fderiv_homExt_apply hg a
  rw [sphere_integral_inner_mul_inner hu.contDiffOn a b] at h1
  rw [show (d : ℝ) / (d + 1) * ⟪firstHarmonic u a, b⟫
    = d * (⟪firstHarmonic u a, b⟫ / ((d : ℝ) + 1)) by ring, ← h1]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have hξ0 : (ξ : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := ne_zero_of_mem_unit_sphere ξ
  have hU : DifferentiableAt ℝ (homExt u) ξ :=
    (hu.contDiffOn.contDiffAt (isOpen_compl_singleton.mem_nhds hξ0)).differentiableAt (by simp)
  have h2 : homExt (fun ζ => (⟪u ζ, b⟫ : ℝ)) = fun x => (⟪homExt u x, b⟫ : ℝ) := rfl
  simp only [h2, conformalField]
  rw [fderiv_inner_apply ℝ hU (differentiableAt_const b)]
  simp

/-- For `d ≠ 2`, `Z_a` is `L²`-orthogonal to `K ∘ u` when `K ∘ u` is tangent along `u`. -/
theorem integral_inner_conformalField_CLM_comp (hd : d ≠ 2) (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a : EuclideanSpace ℝ (Fin (d + 1)))
    (K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (hK : ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ⟪u ξ, K (u ξ)⟫ = 0) :
    ∫ ξ, ⟪conformalField u a ξ, K (u ξ)⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  have hZ := conformalField_isLinkVariation hu a
  have hV : IsLinkVariation u (fun ξ => K (u ξ)) :=
    ⟨contDiffOn_homExt_CLM_comp K hu.contDiffOn, hK⟩
  have h1 := shiftedJacobiBilin_conformalField hu hharm 0 a hV
  have h2 := jacobiForm_zero_CLM_bilin_vanish u hu hharm K (conformalField u a) hZ.1
  have h3 : shiftedJacobiBilin 0 u (conformalField u a) (fun ξ => K (u ξ)) = 0 := by
    refine Eq.trans ?_ h2
    unfold shiftedJacobiBilin
    refine integral_congr_ae (.of_forall fun ξ => ?_)
    simp only
    ring
  rw [h3] at h1
  have hd' : (0 : ℝ) - d + 2 ≠ 0 := fun h => hd (by
    have h' : (d : ℝ) = 2 := by linarith
    exact_mod_cast h')
  exact (mul_eq_zero.mp h1.symm).resolve_left hd'

/-- `eq:conformal`, second identity, for an arbitrary shift `h` and `d ≠ 2`:
`H_h(Z_a, W_b) = (h - d + 2) d / (d + 1) ⟨A a, b⟩`. -/
theorem shiftedJacobiBilin_conformalField_linkTestField (hd : d ≠ 2) (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ)
    (a : EuclideanSpace ℝ (Fin (d + 1))) (b : EuclideanSpace ℝ (Fin (k + 1))) :
    shiftedJacobiBilin h u (conformalField u a) (linkTestField u b)
      = (h - d + 2) * ((d : ℝ) / (d + 1)) * ⟪firstHarmonic u a, b⟫ := by
  have hZ := conformalField_isLinkVariation hu a
  rw [shiftedJacobiBilin_conformalField hu hharm h a (linkTestField_isLinkVariation u hu b),
    mul_assoc, ← integral_inner_conformalField hu a b]
  congr 1
  -- `K_b = b ūᵀ - ū bᵀ`; `K_b u` is tangent, hence orthogonal to `Z_a`.
  set K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    (innerSL ℝ (sphereAverage u)).smulRight b
      - (innerSL ℝ b).smulRight (sphereAverage u) with hKdef
  have hKa : ∀ y, K y = (⟪sphereAverage u, y⟫ : ℝ) • b - (⟪b, y⟫ : ℝ) • sphereAverage u :=
    fun y => by simp [hKdef]
  have hK : ∀ y, (⟪y, K y⟫ : ℝ) = 0 := fun y => by
    rw [hKa, inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm b y,
      real_inner_comm (sphereAverage u) y]
    ring
  have h0 := integral_inner_conformalField_CLM_comp hd hu hharm a K fun ξ _ => hK (u ξ)
  have c1 : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      conformalField u a ξ := continuous_sphere_restrict hZ.1.continuousOn
  have c2 : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have i1 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪conformalField u a ξ, b⟫ : ℝ)) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (c1.inner continuous_const)
  have i2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪conformalField u a ξ, K (u ξ)⟫ : ℝ)) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (c1.inner (K.continuous.comp c2))
  rw [← sub_zero (∫ ξ, ⟪conformalField u a ξ, b⟫
    ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))), ← h0, ← integral_sub i1 i2]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have hp : (⟪conformalField u a ξ, u ξ⟫ : ℝ) = 0 := by
    rw [real_inner_comm]
    exact hZ.2 ξ ξ.2
  simp only [linkTestField]
  rw [inner_sub_right, inner_sub_right, real_inner_smul_right, hp, ← hKa]
  ring

end HarmonicMap
