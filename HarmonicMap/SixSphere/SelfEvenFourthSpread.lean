module

public import Mathlib.Analysis.Real.Sqrt
public import HarmonicMap.SixSphere.SelfMultiplierFourth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fourth moment of the skew differences

III.3C.3, `main.tex` lines 12534–12592. The two cubic cross terms
vanish by centering. The six-variable fourth moment estimate then
controls the mixed scalar and skew cost, including at zero variance.
-/

open Finset

public section

namespace HarmonicMap

/-- Fourth-power sum and mixed cost for the angular-linear quadratic in (RE9). -/
theorem self_even_fourth_spread {δ : Fin 6 → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (h₀ : ∑ i, δ i = 0) (h₂ : ∑ i, δ i ^ 2 = 7 * v) :
    let w := fun i j => δ i - δ j
    (∑ i, ∑ j, w i j ^ 4) = 12 * (∑ i, δ i ^ 4) + 6 * (7 * v) ^ 2 ∧
      Real.sqrt (∑ i, ∑ j, w i j ^ 4) ≤ 26.82 * v ∧
      ∀ q : ℝ, 0 ≤ q → q ≤ 49.48 →
        2 * q * (16 * (2 * 2 + 7) / 9) / 121 * Real.sqrt (∑ i, ∑ j, w i j ^ 4) ≤ 430 * v := by
  intro w
  have he (i j) : w i j ^ 4 = δ i ^ 4 + δ j ^ 4 + 6 * (δ i ^ 2 * δ j ^ 2) -
      4 * (δ i ^ 3 * δ j) - 4 * (δ i * δ j ^ 3) := by
    unfold w
    ring
  have hw : (∑ i, ∑ j, w i j ^ 4) = 12 * (∑ i, δ i ^ 4) + 6 * (7 * v) ^ 2 := by
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, h₀, h₂,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hs : Real.sqrt (∑ i, ∑ j, w i j ^ 4) ≤ 26.82 * v := by
    have h₄ := self_multiplier_fourth δ h₀
    rw [h₂] at h₄
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith only [hw, h₄, sq_nonneg v]
  refine ⟨hw, hs, fun q hq hq' => ?_⟩
  refine (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ 2 * q * (16 * (2 * 2 + 7) / 9) / 121)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hq' hv, hv]

end HarmonicMap
