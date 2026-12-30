module

public import HarmonicMap.SixSphere.SelfAngularFrame
public import HarmonicMap.Defs.ConformalField
public import HarmonicMap.Defs.Link
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import HarmonicMap.Link.ColumnForms
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Axial curves in the cylindrical coordinates

III.2A.1–2, `main.tex` lines 10425–10444 and 10528–10531. Holding the
angular variable fixed gives a curve on the unit sphere with velocity
the tangential projection of the axial unit vector.
-/

open Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

/-- The cylindrical curve at fixed angle, its height, radius and velocity. -/
theorem self_angular_curve (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ x, ⟪B x, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1) (η : sphere (0 : 𝔽) 1) (t : ℝ) :
    let z := Real.tanh
    let r := fun T : ℝ => (Real.cosh T)⁻¹
    let c := fun T => B (r T • (η : 𝔽)) + z T • a
    0 < r t ∧ Real.sqrt (1 - z t ^ 2) = r t ∧ ‖c t‖ = 1 ∧ ⟪c t, a⟫ = z t ∧
      HasDerivAt c (a - z t • c t) t := by
  intro z r c
  have hp := Real.cosh_pos t
  have hr : 0 < r t := inv_pos.mpr hp
  have hs : 1 - z t ^ 2 = r t ^ 2 := by
    unfold z r
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
    exact Real.cosh_sq_sub_sinh_sq t
  refine ⟨hr, by rw [hs, Real.sqrt_sq hr.le], ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold c
    rw [self_angular_norm B a h ha, norm_smul, mem_sphere_zero_iff_norm.mp η.2,
      mul_one, Real.norm_eq_abs, sq_abs, ← hs, sub_add_cancel, one_pow]
  · unfold c
    rw [inner_add_left, h, zero_add, real_inner_smul_left, real_inner_self_eq_norm_sq,
      ha, one_pow, mul_one]
  · have dr : HasDerivAt r (-(z t * r t)) t := by
      refine ((Real.hasDerivAt_cosh t).inv hp.ne').congr_deriv ?_
      unfold z r
      rw [Real.tanh_eq_sinh_div_cosh]
      ring
    have dz : HasDerivAt z (1 - z t ^ 2) t := by
      have hz : z = Real.sinh / Real.cosh := by
        funext x
        rw [Pi.div_apply, show z x = Real.tanh x from rfl, Real.tanh_eq_sinh_div_cosh]
      rw [hs, hz]
      refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) hp.ne').congr_deriv ?_
      rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq, one_div, inv_pow]
    have hc : c = (fun T => r T • B η) + (fun T => z T • a) := by
      funext T
      simp only [c, map_smul, Pi.add_apply]
    rw [hc]
    refine ((dr.smul_const (B η)).add (dz.smul_const a)).congr_deriv ?_
    simp only [Pi.add_apply]
    module

/-- The axial derivative of the link along a cylindrical curve is its conformal field. -/
theorem self_angular_curve_link (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼)
    (h : ∀ x, ⟪B x, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1) (η : sphere (0 : 𝔽) 1) (t : ℝ)
    {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (Ω : 𝔼) :
    let z := Real.tanh
    let r := fun T : ℝ => (Real.cosh T)⁻¹
    let c := fun T => B (r T • (η : 𝔽)) + z T • a
    HasDerivAt (fun T => u (c T) - Ω) (conformalField u a (c t)) t := by
  intro z r c
  have hc (T : ℝ) : c T ∈ sphere (0 : 𝔼) 1 :=
    mem_sphere_zero_iff_norm.mpr (self_angular_curve B a h ha η T).2.2.1
  have dc : HasDerivAt c (a - z t • c t) t := (self_angular_curve B a h ha η t).2.2.2.2
  have du := hasFDerivAt_homExt_sphere hu.contDiffOn (hc t)
  have hd := du.comp_hasDerivAt t dc
  have he : homExt u ∘ c = fun T => u (c T) := funext fun T => homExt_apply_sphere u (hc T)
  rw [he, map_sub, map_smul, fderiv_homExt_apply_self_eq_zero hu.contDiffOn
    (ne_of_mem_sphere (hc t) one_ne_zero), smul_zero, sub_zero] at hd
  exact hd.sub_const Ω

end HarmonicMap
