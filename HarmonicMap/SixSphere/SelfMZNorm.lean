module

public import HarmonicMap.SixSphere.SelfXOBoundedPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two-term tail of a radial source

III.7B.2–3 of `main.tex`, table (7B.1). Bound the mixed term by
Cauchy–Schwarz in the height law and in the angular space.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The two scalar tail bounds give a norm bound for the vector source. -/
theorem self_mz_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : 𝔼) (ha : ‖a‖ = 1) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hg : ContinuousOn g (Icc (-1) 1))
    (b v : E) {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, ‖f t‖ ^ 2 ∂ν) ≤ p ^ 2 → (∫ t, ‖g t‖ ^ 2 ∂ν) ≤ q ^ 2 →
      (∫ t, ‖f t • b + g t • v‖ ^ 2 ∂ν) ≤ (p * ‖b‖ + q * ‖v‖) ^ 2 := by
  intro ν h₁ h₂
  simp only [Real.norm_eq_abs, sq_abs] at h₁ h₂
  have hfg : |∫ t, f t * g t ∂ν| ≤ p * q :=
    (self_xo_scalar_pair a ha hf hg).trans
      (mul_le_mul ((Real.sqrt_le_sqrt h₁).trans_eq (Real.sqrt_sq hp))
        ((Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq hq)) (Real.sqrt_nonneg _) hp)
  have hcross : ⟪b, v⟫ * (∫ t, f t * g t ∂ν) ≤ ‖b‖ * ‖v‖ * (p * q) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_real_inner_le_norm b v) hfg (abs_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have he (t : ℝ) : ‖f t • b + g t • v‖ ^ 2 =
      ‖b‖ ^ 2 * f t ^ 2 + ‖v‖ ^ 2 * g t ^ 2 + (2 * ⟪b, v⟫) * (f t * g t) := by
    simp only [norm_add_sq_real, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have i₁ : Integrable (fun t => f t ^ 2) ν := self_pair_integrable a ha (hf.pow 2)
  have i₂ : Integrable (fun t => g t ^ 2) ν := self_pair_integrable a ha (hg.pow 2)
  have i₃ : Integrable (fun t => f t * g t) ν := self_pair_integrable a ha (hf.mul hg)
  have i₄ : Integrable (fun t => ‖b‖ ^ 2 * f t ^ 2 + ‖v‖ ^ 2 * g t ^ 2) ν :=
    (i₁.const_mul _).add (i₂.const_mul _)
  simp_rw [he]
  rw [integral_add i₄ (i₃.const_mul _),
    integral_add (i₁.const_mul _) (i₂.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul]
  linarith only [hcross, mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖b‖),
    mul_le_mul_of_nonneg_left h₂ (sq_nonneg ‖v‖)]

end HarmonicMap
