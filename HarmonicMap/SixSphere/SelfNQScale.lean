module

public import HarmonicMap.SixSphere.SelfNNDot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Normalization of the lowering rows

III.7B.7 of `main.tex`. Use the full unrounded input intervals for
all products before forming the matrix coefficients.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The symmetric factor in the lowering products. -/
theorem self_nq_sym_scale :
    (Real.sqrt 120)⁻¹ ∈ Icc 0.09128709 0.09128710 := by
  have he : ((Real.sqrt 120)⁻¹) ^ 2 = (120 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · exact le_of_sq_le_sq (by rw [he]; norm_num) (by positivity)
  · exact le_of_sq_le_sq (by rw [he]; norm_num) (by norm_num)

/-- The skew factor in the lowering products. -/
theorem self_nq_skew_scale :
    (Real.sqrt 30)⁻¹ ∈ Icc 0.18257418 0.18257419 := by
  have he : ((Real.sqrt 30)⁻¹) ^ 2 = (30 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · exact le_of_sq_le_sq (by rw [he]; norm_num) (by positivity)
  · exact le_of_sq_le_sq (by rw [he]; norm_num) (by norm_num)

/-- The unscaled form of the corner test. -/
theorem self_nq_dot {x y : 𝓡} {a b c d e f A B C D E F m n : ℝ}
    (hx : selfNFWithin x a b c d e f) (hy : selfNFWithin y A B C D E F)
    (p q r s t v : ℝ)
    (h₁ : selfNNRange a b A B p q) (h₂ : selfNNRange c d C D r s)
    (h₃ : selfNNRange e f E F t v) (h₄ : selfNNRange 1 1 (p + r + t) (q + s + v) m n) :
    selfNJDot x y ∈ Icc m n := by
  simpa only [one_mul] using
    self_nn_dot hx hy (show (1 : ℝ) ∈ Icc 1 1 from ⟨le_rfl, le_rfl⟩)
      p q r s t v h₁ h₂ h₃ h₄

end HarmonicMap
