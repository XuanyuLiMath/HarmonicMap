module

public import HarmonicMap.SixSphere.SelfOCBound
public import HarmonicMap.SixSphere.SelfModeLine
public import HarmonicMap.SixSphere.SelfHTVectors
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The scaled angular derivative of degree two

III.5G.2 of `main.tex`. Use the Frobenius sum in every transverse
order for the derivative, which has only the third scalar argument.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- The derivative coefficients, including the tangential complement. -/
theorem self_ec_coefficient (h : ℝ) (p : ℕ) (hp : p ≤ 4) :
    selfOCBlock true false p 0 0 h ≤ 0.655 * h ^ 2 := by
  interval_cases p <;> norm_num [selfOCBlock] <;> linarith only [sq_nonneg h]

/-- Dual estimate for the weighted cubic against the derivative of the quadratic. -/
theorem self_ec_derivative (b v : 𝔽) {r z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hz : z ^ 2 = 1 - r ^ 2) {B D : Fin 6 → 𝓛}
    (hb : ∀ l, B l ∈ sphericalHarmonic 5 2) (hD : ∀ l, D l ∈ sphericalHarmonic 5 3) :
    let x := 1 - r ^ 2
    let σ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let d := (13 + 6 * x) • b + (16 : ℝ) • v
    let N := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (D k))
    let Y := (∑ k, ‖D k‖ ^ 2) + 0.5 * ‖N‖ ^ 2
    |2 * z * selfModeInteraction 0 (-d) d B D| ≤
      Real.sqrt (0.655 * (4 * x) * (31.7 * σ)) * Real.sqrt (∑ k, ‖B k‖ ^ 2) *
        Real.sqrt Y := by
  intro x σ d N Y
  obtain ⟨a, ha, he⟩ : ∃ a : 𝔽, ‖a‖ = 1 ∧ ‖d‖ • a = d := by
    by_cases hd : d = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [hd]⟩
    · exact ⟨‖d‖⁻¹ • d, norm_smul_inv_norm hd, smul_inv_smul₀ (norm_ne_zero_iff.mpr hd) d⟩
  let t := 2 * z * ‖d‖
  have ht : 0.655 * t ^ 2 ≤ 0.655 * (4 * x) * (31.7 * σ) := by
    have hd : ‖d‖ ^ 2 ≤ 31.7 * σ := (self_ht_vectors b v hr hr').2.1
    unfold t
    rw [mul_pow, mul_pow, ← show z ^ 2 = x from hz]
    linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg z)]
  have hc (p : ℕ) (hp : p ≤ 4) := (self_ec_coefficient t p hp).trans ht
  have hh := self_oc_bound ha true false 0 0 t hc hb hD
  have hi : 2 * z * selfModeInteraction 0 (-d) d B D =
      selfModeInteraction ((0 - 0 : ℝ) • a) ((0 - t) • a) ((0 + t) • a) B D := by
    rw [← he, ← neg_smul]
    conv_lhs => rw [← zero_smul ℝ a, self_mode_line]
    rw [self_mode_line]
    unfold t
    ring
  rw [hi]
  refine hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_self _ (by positivity)))
      (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))

end HarmonicMap
