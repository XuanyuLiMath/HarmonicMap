module

public import HarmonicMap.SixSphere.SelfMKConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The skew block after elimination of the fifth mode

III.7C.2 of `main.tex`. Retain the sharper denominator bound until
the multiplier has been estimated in the Schur complement.
-/

public section

namespace HarmonicMap

/-- The denominator, Schur complement and multiplier of the skew block. -/
theorem self_mk_skew_block {t : ℝ} (ht : 0.05 ≤ t) :
    let D := 18.5 + 7.12 * t + 0.90 * selfMGC ^ 2 / selfMGD
    let k := 0.90 * selfMGC / D
    let Q := 18.5 + 0.90 * selfMGD - 0.90 * selfMGC * k
    66.5 ≤ D ∧ 25 ≤ Q ∧ 0 ≤ k ∧ k ≤ 0.51 := by
  intro D k Q
  obtain ⟨hd, -, hc, hc', hr, -⟩ := self_mk_constants
  have hD : 66.862 ≤ D := by
    unfold D
    rw [mul_div_assoc]
    linarith only [ht, hr]
  have hpos : 0 < D := by linarith only [hD]
  have hk : 0 ≤ k := div_nonneg (by linarith only [hc]) hpos.le
  have hk' : k ≤ 0.506 := by
    apply (div_le_iff₀ hpos).2
    linarith only [hc', hD]
  refine ⟨by linarith only [hD], ?_, hk, by linarith only [hk']⟩
  unfold Q
  linarith only [hd, mul_le_mul_of_nonneg_right hc'.le hk, hk']

end HarmonicMap
