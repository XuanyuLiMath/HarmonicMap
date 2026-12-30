module

public import HarmonicMap.SixSphere.SelfAngularPoles
public import HarmonicMap.SixSphere.SelfAngularDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The radial form on two powers

III.2A.3, `main.tex` lines 10667–10713. The derivative in cylinder time
gives an integrand involving only the height and the radius. The two
moments in the formula are integrable exactly in the range needed here.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Derivative of a real power of the radius along the cylinder. -/
theorem self_trial_power_derivative (i t : ℝ) :
    let r := fun T => (Real.cosh T)⁻¹
    HasDerivAt (fun T => r T ^ i) (-i * Real.tanh t * r t ^ i) t := by
  intro r
  have hp := Real.cosh_pos t
  have hr : 0 < r t := inv_pos.mpr hp
  have hd : HasDerivAt r (-(Real.tanh t * r t)) t := by
    refine ((Real.hasDerivAt_cosh t).inv hp.ne').congr_deriv ?_
    unfold r
    rw [Real.tanh_eq_sinh_div_cosh]
    ring
  refine (hd.rpow_const (p := i) (Or.inl hr.ne')).congr_deriv ?_
  rw [Real.rpow_sub hr, Real.rpow_one]
  field_simp

private theorem trial_power_point {r z : ℝ} (hr : 0 < r) (hs : r ^ 2 = 1 - z ^ 2)
    (m i j : ℝ) :
    (r ^ 2)⁻¹ * (-i * z * r ^ i) * (-j * z * r ^ j) +
      (25 / 4 - m * (r ^ 2)⁻¹) * r ^ i * r ^ j =
      (i * j - m) * r ^ (i + j - 2) + (25 / 4 - i * j) * r ^ (i + j) := by
  rw [Real.rpow_sub hr, Real.rpow_two, Real.rpow_add hr]
  have hz : z ^ 2 = 1 - r ^ 2 := by linarith only [hs]
  field_simp
  ring_nf
  rw [hz]
  ring

/-- Evaluation of the comparison form on any two admissible real powers. -/
theorem self_trial_power (a : 𝔼) (ha : ‖a‖ = 1) (m i j : ℝ) (hij : -4 < i + j) :
    let z := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
    let r := fun ξ => Real.sqrt (1 - z ξ ^ 2)
    let M := fun p : ℝ => ∫ ξ, r ξ ^ p ∂μ
    let D := fun (p : ℝ) ξ => -p * z ξ * r ξ ^ p
    let I := fun ξ => (r ξ ^ 2)⁻¹ * D i ξ * D j ξ +
      (25 / 4 - m * (r ξ ^ 2)⁻¹) * r ξ ^ i * r ξ ^ j
    Integrable I μ ∧
      (∫ ξ, I ξ ∂μ) = (i * j - m) * M (i + j - 2) + (25 / 4 - i * j) * M (i + j) := by
  intro z r M D I
  have ih : Integrable (fun ξ => r ξ ^ (i + j - 2)) μ :=
    (self_angular_powers a ha (j := i + j - 2) (by linarith only [hij])).1
  have ik : Integrable (fun ξ => r ξ ^ (i + j)) μ :=
    (self_angular_powers a ha (j := i + j) (by linarith only [hij])).1
  have he : I =ᵐ[μ] fun ξ => (i * j - m) * r ξ ^ (i + j - 2) +
      (25 / 4 - i * j) * r ξ ^ (i + j) := by
    filter_upwards [(self_angular_poles a ha).2.1] with ξ hξ
    exact trial_power_point (Real.sqrt_pos.mpr hξ) (Real.sq_sqrt hξ.le) m i j
  refine ⟨((ih.const_mul (i * j - m)).add (ik.const_mul (25 / 4 - i * j))).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_add (ih.const_mul _) (ik.const_mul _),
    integral_const_mul, integral_const_mul]

end HarmonicMap
