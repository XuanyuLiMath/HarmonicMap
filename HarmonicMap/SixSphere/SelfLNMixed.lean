module

public import HarmonicMap.Defs.SelfLL
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Off-diagonal errors in the three columns of (FI1)

III.7B.1 of `main.tex`. Bound the two square roots in the mixed
coefficient, then use the same moment interval for all three columns.
-/

open MeasureTheory

public section

namespace HarmonicMap

private theorem ln_mixed_roots :
    0.16495 ≤ Real.sqrt (4 / 147) ∧ Real.sqrt (4 / 147) ≤ 0.16496 ∧
    4.08268 ≤ 22 * Real.sqrt 27 / 28 ∧ 22 * Real.sqrt 27 / 28 ≤ 4.08270 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num

/-- Each off-diagonal entry of (EV5) is within 0.015 of its value in (FI1). -/
theorem self_ln_mixed {ν : Measure ℝ} {p g δ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1.15)
    (hg : 0 ≤ g) (hg' : g ≤ 8.6) (hd : 0 ≤ δ) (hd' : δ ≤ 0.30)
    (ht : -0.629 ≤ 8.4 * selfLKZero ν * selfLKTwo ν)
    (ht' : 8.4 * selfLKZero ν * selfLKTwo ν ≤ -0.628) :
    let k := 0.52 * g + δ
    let Y := selfLLLY p g 0.8
    let L := selfLLLA p g 0.8
    |selfLKP ν Y k 0.8 - (-3.88 + 0.949 * p + 2.664 * g + 4.083 * δ)| ≤ 0.015 ∧
    |selfLKP ν L k 0.8 - (-6.99 + 0.949 * p + 2.255 * g + 4.083 * δ)| ≤ 0.015 ∧
    |selfLKP ν (L - 12.67) k 0.8 - (-9.08 + 0.949 * p + 2.255 * g + 4.083 * δ)| ≤ 0.015 := by
  obtain ⟨hx, hx', hy, hy'⟩ := ln_mixed_roots
  have hk : 0 ≤ 0.52 * g + δ := by positivity
  have hxp := mul_le_mul_of_nonneg_right hx hp
  have hxp' := mul_le_mul_of_nonneg_right hx' hp
  have hxg := mul_le_mul_of_nonneg_right hx hg
  have hxg' := mul_le_mul_of_nonneg_right hx' hg
  have hyk := mul_le_mul_of_nonneg_right hy hk
  have hyk' := mul_le_mul_of_nonneg_right hy' hk
  dsimp only [selfLKP, selfLLLY, selfLLLA]
  refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith only [hp, hp', hg, hg', hd, hd', ht, ht', hx, hx', hxp, hxp', hxg, hxg', hyk, hyk']

end HarmonicMap
