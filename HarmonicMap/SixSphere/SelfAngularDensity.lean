module

public import HarmonicMap.SixSphere.SelfSignedLaw
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cylindrical density for angular integration

III.2A.1, `main.tex` lines 10425–10444. The substitution z = tanh T
maps the real line bijectively onto the open height interval. Its
Jacobian contributes two more powers of the radius to the density.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Change of variables from the open height interval to the entire cylinder. -/
theorem self_angular_density (f : ℝ → V) :
    (∫ z in Ioo (-1 : ℝ) 1, ((15 / 16 : ℝ) * (1 - z ^ 2) ^ 2) • f z) =
      (∫ t : ℝ, ((15 / 16 : ℝ) * ((Real.cosh t)⁻¹) ^ 6) • f (Real.tanh t)) ∧
    (IntegrableOn (fun z => ((15 / 16 : ℝ) * (1 - z ^ 2) ^ 2) • f z) (Ioo (-1 : ℝ) 1) ↔
      Integrable (fun t : ℝ => ((15 / 16 : ℝ) * ((Real.cosh t)⁻¹) ^ 6) • f (Real.tanh t))) := by
  let J := fun t : ℝ => ((Real.cosh t)⁻¹) ^ 2
  let g := fun z : ℝ => ((15 / 16 : ℝ) * (1 - z ^ 2) ^ 2) • f z
  have hd : ∀ t ∈ univ, HasDerivWithinAt Real.tanh (J t) univ t := by
    intro t _
    apply HasDerivAt.hasDerivWithinAt
    have hz : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
    rw [hz]
    refine ((Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t)
      (Real.cosh_pos t).ne').congr_deriv ?_
    unfold J
    rw [← pow_two, ← pow_two, Real.cosh_sq_sub_sinh_sq, one_div, inv_pow]
  have hw (t : ℝ) : |J t| • g (Real.tanh t) =
      ((15 / 16 : ℝ) * ((Real.cosh t)⁻¹) ^ 6) • f (Real.tanh t) := by
    have hs : 1 - Real.tanh t ^ 2 = ((Real.cosh t)⁻¹) ^ 2 := by
      have hp := Real.cosh_pos t
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp
      exact Real.cosh_sq_sub_sinh_sq t
    unfold J g
    rw [abs_of_nonneg (sq_nonneg _), smul_smul, hs]
    congr 1
    ring
  have he := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd
    Real.tanh_bijOn.injOn g
  have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd
    Real.tanh_bijOn.injOn g
  simp only [Real.tanh_bijOn.image_eq, hw, setIntegral_univ, integrableOn_univ] at he hi
  exact ⟨he, hi⟩

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1

/-- Integrate against the signed height law directly in the cylindrical coordinate. -/
theorem self_angular_density_law (a : 𝔼) (ha : ‖a‖ = 1) (f : ℝ → V) :
    let ν := (sphereMeasure 𝔼).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ z, f z ∂ν) =
      (∫ t : ℝ, ((15 / 16 : ℝ) * ((Real.cosh t)⁻¹) ^ 6) • f (Real.tanh t)) ∧
    (Integrable f ν ↔
      Integrable (fun t : ℝ => ((15 / 16 : ℝ) * ((Real.cosh t)⁻¹) ^ 6) • f (Real.tanh t))) := by
  intro ν
  have hc : Continuous fun z : ℝ => (15 / 16 : ℝ) * (1 - z ^ 2) ^ 2 :=
    continuous_const.mul ((continuous_const.sub (continuous_id.pow 2)).pow 2)
  have hρ (z : ℝ) : (ENNReal.ofReal ((15 / 16 : ℝ) * (1 - z ^ 2) ^ 2)).toReal =
      (15 / 16 : ℝ) * (1 - z ^ 2) ^ 2 := ENNReal.toReal_ofReal (by positivity)
  unfold ν
  rw [self_signed_law a ha, ← restrict_Ioo_eq_restrict_Ioc,
    integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integrable_withDensity_iff_integrable_smul' hc.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [hρ]
  exact self_angular_density f

end HarmonicMap
