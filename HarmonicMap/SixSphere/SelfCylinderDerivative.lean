module

public import HarmonicMap.Defs.Link
import HarmonicMap.Calculus.ConformalField
import HarmonicMap.Calculus.LinearHomExt
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.Ring

/-!
# Weighted height derivative for the cylindrical stress identity

III.2A.2, `main.tex` lines 10556–10574. Differentiating the squared
radius factor reverses the sign of the quadratic height correction
in the product rule for the energy test.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The directional derivative of the weighted height times the energy density. -/
theorem self_cylinder_derivative {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (a : 𝔼)
    (ha : ‖a‖ = 1) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun x : 𝔼 => (⟪x, a⟫ : ℝ)
    let E := gradNormSq (homExt u)
    fderiv ℝ (homExt fun x => (1 - z x ^ 2) * (z x * E x)) ξ a =
      (1 - z ξ ^ 2) * ((1 - z ξ ^ 2) * E ξ + z ξ * fderiv ℝ E ξ a) := by
  intro z E
  have hz : ContDiffOn ℝ ∞ z {0}ᶜ := (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have hE : ContDiffOn ℝ ∞ E {0}ᶜ :=
    contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton
  have dz := hasFDerivAt_homExt_sphere (d := 6) (contDiffOn_homExt_of_contDiffOn hz) hξ
  have dg := hasFDerivAt_homExt_sphere (d := 6)
    (contDiffOn_homExt_of_contDiffOn (hz.mul hE)) hξ
  have hz' : fderiv ℝ (homExt z) ξ a = 1 - z ξ ^ 2 := by
    have he : (fun x : 𝔼 => innerSL ℝ a x) = z := by
      funext x
      rw [innerSL_apply_apply, real_inner_comm]
    have h := conformalField_clm (d := 6) (innerSL ℝ a) a hξ
    rw [conformalField, he, innerSL_apply_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, ha, one_pow, smul_eq_mul, real_inner_comm ξ a] at h
    simpa only [z, pow_two] using h
  have hg' : fderiv ℝ (homExt fun x => z x * E x) ξ a =
      E ξ + z ξ * fderiv ℝ E ξ a + E ξ * z ξ ^ 2 := by
    simpa only [ha, one_pow, one_mul, E, z] using
      fderiv_homExt_inner_mul_gradNormSq hu.contDiffOn a hξ
  rw [show (fun x => (1 - z x ^ 2) * (z x * E x)) =
      (fun x => (1 - z x * z x) * (z x * E x)) by simp only [pow_two]]
  refine (congrArg (fun T => T a) (((dz.mul dz).const_sub 1).mul dg).fderiv).trans ?_
  simp only [Pi.mul_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, hz', hg',
    homExt_apply_sphere (d := 6) _ hξ]
  ring

end HarmonicMap
