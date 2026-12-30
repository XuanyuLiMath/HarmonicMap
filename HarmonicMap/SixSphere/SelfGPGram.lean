module

public import HarmonicMap.SixSphere.SelfGPArc
import HarmonicMap.SixSphere.SelfEvenMoments
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted moments for the fourth projection

III.4A.6, `main.tex` lines 14064–14079. Multiplication by squared
height plus 1/25 cancels the denominator. The resulting recurrence
expresses all three Gram entries in terms of the reciprocal integral.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem gp_gram_bounds (I : ℕ → ℝ) (h : I 0 < 10.18)
    (hs : ∀ k : ℕ, I (k + 1) + 1 / 25 * I k =
      15 / ((2 * (k : ℝ) + 1) * (2 * k + 3) * (2 * k + 5)) -
      15 / ((2 * ((k + 1 : ℕ) : ℝ) + 1) * (2 * ((k + 1 : ℕ) : ℝ) + 3) *
        (2 * ((k + 1 : ℕ) : ℝ) + 5))) :
    I 2 - (1 / 25 + 1 / 25) * I 1 + 1 / 25 * (1 / 25) * I 0 ≤ 0.0576 ∧
      0.00363 ≤ I 3 - (1 / 25 + 3 / 11) * I 2 + 1 / 25 * (3 / 11) * I 1 ∧
      I 4 - (3 / 11 + 3 / 11) * I 3 + 3 / 11 * (3 / 11) * I 2 ≤ 0.00234 := by
  have h₀ := hs 0
  have h₁ := hs 1
  have h₂ := hs 2
  have h₃ := hs 3
  norm_num at h₀ h₁ h₂ h₃
  exact ⟨by linarith only [h, h₀, h₁], by linarith only [h, h₀, h₁, h₂],
    by linarith only [h, h₀, h₁, h₂, h₃]⟩

/-- Bounds on the two diagonal entries and the signed mixed entry in (GP2). -/
theorem self_gp_gram (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun t : ℝ => t ^ 2
    let s := fun t => 1 - x t
    let A := fun t => x t - 1 / 25
    let B := fun t => x t * (x t - 3 / 11)
    let w := fun t => s t / (x t + 1 / 25)
    (∫ t, w t * A t ^ 2 ∂ν) ≤ 0.0576 ∧
      0.00363 ≤ (∫ t, w t * A t * B t ∂ν) ∧
      (∫ t, w t * B t ^ 2 ∂ν) ≤ 0.00234 := by
  intro ν x s A B w
  let G (k : ℕ) (t : ℝ) := w t * x t ^ k
  let I (k : ℕ) := ∫ t, G k t ∂ν
  have hd (t : ℝ) : x t + 1 / 25 ≠ 0 := by unfold x; positivity
  have cx : Continuous x := continuous_id.pow 2
  have cw : Continuous w := (continuous_const.sub cx).div (cx.add continuous_const) hd
  have hi (k : ℕ) : Integrable (G k) ν :=
    self_pair_integrable a ha (cw.mul (cx.pow k)).continuousOn
  have hx (k : ℕ) : Integrable (fun t => x t ^ k) ν :=
    self_pair_integrable a ha (cx.pow k).continuousOn
  have hm (k : ℕ) : (∫ t, x t ^ k ∂ν) =
      15 / ((2 * (k : ℝ) + 1) * (2 * k + 3) * (2 * k + 5)) :=
    (self_even_moments a ha k).2.1
  have h₀ : I 0 < 10.18 := by
    simp only [I, G, pow_zero, mul_one]
    exact self_gp_arc a ha
  have entry (k : ℕ) (u v : ℝ) (f : ℝ → ℝ)
      (he : ∀ t, f t = G k t * (x t - u) * (x t - v)) :
      (∫ t, f t ∂ν) = I (k + 2) - (u + v) * I (k + 1) + u * v * I k := by
    have h (t) : f t = G (k + 2) t - (u + v) * G (k + 1) t + u * v * G k t := by
      rw [he]
      unfold G
      rw [pow_succ _ (k + 1), pow_succ _ k]
      ring
    have hsum := integral_add ((hi (k + 2)).sub ((hi (k + 1)).const_mul (u + v)))
      ((hi k).const_mul (u * v))
    simp only [Pi.sub_apply] at hsum
    rw [integral_congr_ae (ae_of_all _ h), hsum,
      integral_sub (hi (k + 2)) ((hi (k + 1)).const_mul _), integral_const_mul, integral_const_mul]
  rw [entry 0 (1 / 25) (1 / 25) (fun t => w t * A t ^ 2) (by intro t; unfold G A; ring),
    entry 1 (1 / 25) (3 / 11) (fun t => w t * A t * B t) (by intro t; unfold G A B; ring),
    entry 2 (3 / 11) (3 / 11) (fun t => w t * B t ^ 2) (by intro t; unfold G B; ring)]
  refine gp_gram_bounds I h₀ fun k => ?_
  have he (t) : G (k + 1) t + 1 / 25 * G k t = x t ^ k - x t ^ (k + 1) := by
    have hw : w t * (x t + 1 / 25) = 1 - x t := div_mul_cancel₀ _ (hd t)
    unfold G
    rw [pow_succ]
    linarith only [congrArg (· * x t ^ k) hw]
  unfold I
  rw [← integral_const_mul, ← integral_add (hi (k + 1)) ((hi k).const_mul _),
    integral_congr_ae (ae_of_all _ he), integral_sub (hx k) (hx (k + 1)), hm, hm]

end HarmonicMap
