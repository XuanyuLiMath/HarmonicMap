module

public import HarmonicMap.SixSphere.SelfDiagonal
import HarmonicMap.SixSphere.Projection

/-!
# Lower bounds on a matched axis for signed variations

III.1.14, `main.tex` lines 7899–7915. The target component contains its
first harmonic. Projecting the matched target axis off the link gives
the lower bound on the conformal energy used for a negative weight.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

variable {u : 𝔼 → 𝔼} {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}

/-- The linear part of the target component has mass `lᵢ / 7`. -/
theorem self_centered_axis_mass (hu : IsSmoothLink 6 6 u) (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (i : Fin 7) :
    firstHarmonicMass u * x i / 7 ≤ ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ := by
  have cy := continuous_inner_const hu.contDiffOn (f i)
  have cx : Continuous fun ξ : sphere (0 : 𝔼) 1 => (⟪(ξ : 𝔼), e i⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have h := sq_integral_le_of_sq_le («μ» := μ)
    (h := fun ξ => (⟪(ξ : 𝔼), e i⟫ * ⟪u ξ, f i⟫ : ℝ))
    (f := fun ξ => ⟪(ξ : 𝔼), e i⟫ ^ 2) (g := fun ξ => ⟪u ξ, f i⟫ ^ 2)
    (integrable_sphere_of_continuous 6 _ (cx.mul cy))
    (integrable_sphere_of_continuous 6 _ (cx.pow 2))
    (integrable_sphere_of_continuous 6 _ (cy.pow 2))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) fun _ => (mul_pow _ _ _).le
  have hx : ∫ ξ, ⟪(ξ : 𝔼), e i⟫ ^ 2 ∂μ = 1 / 7 := by
    simp only [pow_two]
    rw [sphere_inner_moment 6, real_inner_self_eq_norm_sq, e.norm_eq_one]
    norm_num
  rw [sphere_integral_inner_mul_inner hu.contDiffOn, hA, real_inner_smul_left,
    real_inner_self_eq_norm_sq, f.norm_eq_one, hx, div_pow, mul_pow] at h
  rw [← self_axis_sq hF hA i]
  push_cast at h
  linarith only [h]

private theorem centered_axis_scalar {l G Y : ℝ} (hg : 0 ≤ G)
    (hy : l / 7 ≤ Y) (h : 36 / 49 * l ≤ G * (1 - Y)) : l - 1 / 7 ≤ G := by
  have hproj := h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hy 1) hg)
  have h7 : 0 < 7 - l := by
    by_contra! hn
    have hz : G * (1 - l / 7) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hg (by linarith only [hn])
    linarith only [hn, hproj, hz]
  apply (mul_le_mul_iff_left₀ h7).mp
  linarith only [hproj, sq_nonneg (l - 1)]

/-- **III.1.14, (J4).** A negative axis weight uses this lower bound for `Gᵢ`. -/
theorem self_centered_axis (hu : IsSmoothLink 6 6 u) (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) (i : Fin 7) :
    let l := firstHarmonicMass u * x i
    l - 1 / 7 ≤ ∫ ξ, ‖conformalField u (e i) ξ‖ ^ 2 ∂μ := by
  intro l
  have cy := continuous_inner_const hu.contDiffOn (f i)
  have cz : Continuous fun ξ : sphere (0 : 𝔼) 1 => conformalField u (e i) ξ :=
    continuous_sphere_restrict (contDiffOn_homExt_conformalField hu.contDiffOn (e i)).continuousOn
  have hy (ξ : sphere (0 : 𝔼) 1) : (0 : ℝ) ≤ 1 - ⟪u ξ, f i⟫ ^ 2 := by
    have h := abs_real_inner_le_norm (u ξ) (f i)
    rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), f.norm_eq_one, one_mul] at h
    exact sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr h)
  have h := sq_integral_le_of_sq_le («μ» := μ)
    (h := fun ξ => (⟪conformalField u (e i) ξ, f i⟫ : ℝ))
    (f := fun ξ => ‖conformalField u (e i) ξ‖ ^ 2) (g := fun ξ => 1 - ⟪u ξ, f i⟫ ^ 2)
    (integrable_sphere_of_continuous 6 _ (cz.inner continuous_const))
    (integrable_sphere_of_continuous 6 _ (cz.norm.pow 2))
    (integrable_sphere_of_continuous 6 _ (continuous_const.sub (cy.pow 2)))
    (fun _ => sq_nonneg _) hy fun ξ => sq_inner_conformalField_le hu (f.norm_eq_one i) (e i) ξ.2
  have hsub : ∫ ξ, (1 - ⟪u ξ, f i⟫ ^ 2) ∂μ = 1 - ∫ ξ, ⟪u ξ, f i⟫ ^ 2 ∂μ := by
    have cy2 : Continuous fun ξ : sphere (0 : 𝔼) 1 => (⟪u ξ, f i⟫ : ℝ) ^ 2 := cy.pow 2
    rw [integral_sub (integrable_const _) (integrable_sphere_of_continuous 6 _ cy2)]
    simp
  rw [integral_inner_conformalField hu, hA, real_inner_smul_left,
    real_inner_self_eq_norm_sq, f.norm_eq_one, hsub] at h
  push_cast at h
  refine centered_axis_scalar (integral_nonneg fun _ => sq_nonneg _)
    (self_centered_axis_mass hu hF hA i) ?_
  unfold l
  rw [← self_axis_sq hF hA i]
  linarith only [h]

end HarmonicMap
