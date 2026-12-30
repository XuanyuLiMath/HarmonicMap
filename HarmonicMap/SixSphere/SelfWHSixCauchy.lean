module

public import HarmonicMap.SixSphere.SelfPairIntegral
public import HarmonicMap.SixSphere.SelfXOCauchy
public import HarmonicMap.Defs.Harmonics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The pairing with a single scalar coefficient

III.4F.2 of `main.tex`. Use the squared mass estimate for a scalar source
against a first angular mode in the Hilbert space on the latitude.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The absolute pairing is bounded by the product of the scalar and profile norms. -/
theorem self_wh_six_cauchy (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ} {V : ℝ → 𝓗}
    (hf : ContinuousOn f (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1))
    (w : 𝓗) {b : ℝ} (hb : 0 ≤ b) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, f t ^ 2 ∂ν) ≤ b ^ 2 →
    |∫ t, f t * ⟪V t, w⟫ ∂ν| ≤ b * Real.sqrt (∫ t, ‖V t‖ ^ 2 ∂ν) * ‖w‖ := by
  intro ν hs
  have hi : Integrable (fun t => f t ^ 2) ν := self_pair_integrable a ha (hf.pow 2)
  have hj : Integrable (fun t => ‖V t‖ ^ 2 * ‖w‖ ^ 2) ν :=
    self_pair_integrable a ha ((hv.norm.pow 2).mul continuousOn_const)
  have hk : Integrable (fun t => f t * ⟪V t, w⟫) ν :=
    self_pair_integrable a ha (hf.mul (hv.inner (𝕜 := ℝ) continuousOn_const))
  have h : (∫ t, f t * ⟪V t, w⟫ ∂ν) ^ 2 ≤
      (∫ t, f t ^ 2 ∂ν) * ∫ t, ‖V t‖ ^ 2 * ‖w‖ ^ 2 ∂ν := by
    refine self_xo_cauchy hi hj hk (ae_of_all _ fun t => ⟨sq_nonneg _, by positivity, ?_⟩)
    rw [mul_pow, ← mul_pow ‖V t‖]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hx : 0 ≤ ∫ t, ‖V t‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hx, mul_assoc]
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right hs (mul_nonneg hx (sq_nonneg _)))

end HarmonicMap
