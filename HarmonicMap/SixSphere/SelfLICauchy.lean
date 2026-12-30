module

public import HarmonicMap.SixSphere.SelfXOBoundedPair

/-!
# The scalar test against the high mean

III.6B.1 of `main.tex`, (EV4). Use the signed height pairing with
unit multiplier and the squared norm bound for the residual test.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- A scalar radial test with norm at most c in an arbitrary strong direction. -/
theorem self_li_cauchy (a : 𝔼) (ha : ‖a‖ = 1) {F : ℝ → 𝔽} {g : ℝ → ℝ}
    (hf : ContinuousOn F (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (b : 𝔽) {c : ℝ} (hc : 0 ≤ c) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, g t ^ 2 ∂ν) ≤ c ^ 2 →
      |∫ t, g t * ⟪b, F t⟫ ∂ν| ≤ c * ‖b‖ * Real.sqrt (∫ t, ‖F t‖ ^ 2 ∂ν) := by
  intro ν h
  have hs := (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hc)
  have hp := self_xo_bounded_pair a ha (w := fun _ => 1) hg continuousOn_const hf b
    zero_le_one (fun _ _ => (abs_one : |(1 : ℝ)| = 1).le)
  simp only [mul_one, real_inner_comm b] at hp
  rw [mul_right_comm] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (norm_nonneg b))
    (Real.sqrt_nonneg _))

end HarmonicMap
