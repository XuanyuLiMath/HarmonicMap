module

public import HarmonicMap.SixSphere.SelfWRSixEval
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The even radial source at angular degree two

III.4C.3, `main.tex` lines 14808–14834. The two vanishing moments
leave only the quartic height term paired with the remainder. A
square completion charges one hundredth of its squared norm.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Bound the squared sum of the even polynomial and its centered remainder. -/
theorem self_aw_two_integral (a : 𝔼) (ha : ‖a‖ = 1) (A B C : ℝ) {η : ℝ → ℝ}
    (hc : ContinuousOn η (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    (∫ t, η t ∂ν) = 0 → (∫ t, q t * η t ∂ν) = 0 →
    (∫ t, (A + B * t ^ 2 + C * (t ^ 2) ^ 2 + η t) ^ 2 ∂ν) ≤
      A ^ 2 + (2 * A * B) / 7 + (B ^ 2 + 2 * A * C) / 21 + 2 * B * C * 15 / 693 +
        101 * C ^ 2 * 15 / 1287 + 1.01 * (∫ t, η t ^ 2 ∂ν) := by
  intro ν q hm hq
  let P := fun t : ℝ => A ^ 2 * (t ^ 2) ^ 0 + (2 * A * B) * (t ^ 2) ^ 1 +
    (B ^ 2 + 2 * A * C) * (t ^ 2) ^ 2 + (2 * B * C) * (t ^ 2) ^ 3 +
    (101 * C ^ 2) * (t ^ 2) ^ 4
  have i₀ : Integrable (fun t => (A + B * t ^ 2 + C * (t ^ 2) ^ 2 + η t) ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  have ip : Integrable P ν := self_pair_integrable a ha (by unfold P; fun_prop)
  have i₁ : Integrable (fun t => 2 * (A + B / 7) * η t) ν :=
    (self_pair_integrable a ha hc).const_mul _
  have i₂ : Integrable (fun t => 2 * B * (q t * η t)) ν :=
    self_pair_integrable a ha (by unfold q; fun_prop)
  have i₃ : Integrable (fun t => 1.01 * η t ^ 2) ν :=
    (self_pair_integrable a ha (hc.pow 2)).const_mul _
  calc
    _ ≤ ∫ t, P t + (2 * (A + B / 7) * η t + 2 * B * (q t * η t)) + 1.01 * η t ^ 2 ∂ν := by
      refine integral_mono i₀ ((ip.add (i₁.add i₂)).add i₃) fun t => ?_
      dsimp only [P, q]
      linarith only [sq_nonneg (10 * C * (t ^ 2) ^ 2 - 0.1 * η t)]
    _ = _ := by
      have h₁ := integral_add (ip.add (i₁.add i₂)) i₃
      have h₂ := integral_add ip (i₁.add i₂)
      simp only [Pi.add_apply] at h₁ h₂
      rw [h₁, h₂, integral_add i₁ i₂]
      simp only [integral_const_mul, hm, hq, mul_zero, add_zero]
      unfold P
      rw [self_wr_six_eval_4 a ha (A ^ 2) (2 * A * B) (B ^ 2 + 2 * A * C)
        (2 * B * C) (101 * C ^ 2)]
      ring

end HarmonicMap
