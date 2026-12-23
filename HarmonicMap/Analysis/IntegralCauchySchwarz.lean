module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Cauchy–Schwarz for integrals, from a pointwise inequality
-/

open MeasureTheory

@[expose] public section

namespace HarmonicMap

/-- Cauchy–Schwarz for integrals, from the pointwise inequality `h² ≤ f g`. -/
theorem sq_integral_le_of_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {h f g : α → ℝ}
    (hh : Integrable h μ) (hf : Integrable f μ) (hg : Integrable g μ) (hf0 : ∀ a, 0 ≤ f a)
    (hg0 : ∀ a, 0 ≤ g a) (hle : ∀ a, h a ^ 2 ≤ f a * g a) :
    (∫ a, h a ∂μ) ^ 2 ≤ (∫ a, f a ∂μ) * ∫ a, g a ∂μ := by
  have key : ∀ t : ℝ, 0 ≤ (∫ a, f a ∂μ) * (t * t) + (2 * ∫ a, h a ∂μ) * t + ∫ a, g a ∂μ := by
    intro t
    have e : (∫ a, f a ∂μ) * (t * t) + (2 * ∫ a, h a ∂μ) * t + ∫ a, g a ∂μ
        = ∫ a, (f a * (t * t) + h a * (2 * t) + g a) ∂μ := by
      rw [integral_add (f := fun a => f a * (t * t) + h a * (2 * t))
        ((hf.mul_const _).add (hh.mul_const _)) hg,
        integral_add (hf.mul_const _) (hh.mul_const _), integral_mul_const, integral_mul_const]
      ring
    rw [e]
    refine integral_nonneg fun a => ?_
    have h1 : |h a| ≤ √(f a) * √(g a) := by
      rw [← Real.sqrt_mul (hf0 a)]; exact Real.abs_le_sqrt (hle a)
    have h2 : -(|h a| * |t|) ≤ h a * t := by rw [← abs_mul]; exact neg_abs_le _
    have h3 : |h a| * |t| ≤ √(f a) * √(g a) * |t| := mul_le_mul_of_nonneg_right h1 (abs_nonneg t)
    have h4 := sq_nonneg (√(f a) * |t| - √(g a))
    have h5 : (√(f a) * |t|) ^ 2 = f a * (t * t) := by
      rw [mul_pow, Real.sq_sqrt (hf0 a), sq_abs, pow_two]
    have h6 := Real.sq_sqrt (hg0 a)
    simp only [Pi.zero_apply]
    nlinarith
  have h := discrim_le_zero key
  rw [discrim] at h
  linarith

end HarmonicMap
