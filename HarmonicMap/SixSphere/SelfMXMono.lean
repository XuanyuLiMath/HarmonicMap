module

public import HarmonicMap.SixSphere.SelfLRLow
import HarmonicMap.SixSphere.SelfMHGram
import Mathlib.Tactic.Linarith

/-!
# Monotonicity of the fixed inverse cost

III.7B.3 of `main.tex`. Evaluate both completed low forms at the
minimizer for the larger quadratic form. The fourth coefficient
is estimated separately and the tail cost is unchanged.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Increasing the low quadratic form and fourth diagonal decreases the inverse cost. -/
theorem self_mx_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ν : Measure ℝ) (x : ℝ → E) (A P Z D A' P' Z' D' r : ℝ)
    (hz : 0 < Z) (ha : 0 < A - P ^ 2 / Z) (hz' : 0 < Z') (ha' : 0 < A' - P' ^ 2 / Z')
    (hd : 0 < D) (hd' : D ≤ D')
    (hs : ∀ u v : E, 0 ≤ (A' - A) * ‖u‖ ^ 2 + 2 * (P' - P) * ⟪u, v⟫ + (Z' - Z) * ‖v‖ ^ 2) :
    selfLRFixed ν A' P' Z' D' r x ≤ selfLRFixed ν A P Z D r x := by
  unfold selfLRFixed
  refine add_le_add (add_le_add ?_ (div_le_div_of_nonneg_left (sq_nonneg _) hd hd')) le_rfl
  let a := selfLLCoeff ν x 0
  let b := selfLLCoeff ν x 2
  let u := selfLRZero A' P' Z' a b
  let v := selfLRTwo A' P' Z' a b
  have hA : 0 < A := lt_of_le_of_lt (div_nonneg (sq_nonneg P) hz.le) (sub_pos.mp ha)
  have hdet : P ^ 2 ≤ A * Z := ((div_lt_iff₀ hz).mp (sub_pos.mp ha)).le
  have h := self_lr_low hz ha a b u v
  have h' := self_lr_low hz' ha' a b u v
  dsimp only at h h'
  have h₀ := self_mh_gram (u - selfLRZero A P Z a b) (v - selfLRTwo A P Z a b)
    A P Z hA hdet
  have h₁ : A' * ‖u‖ ^ 2 + 2 * P' * ⟪u, v⟫ + Z' * ‖v‖ ^ 2 +
      (⟪a, u⟫ + ⟪b, v⟫) + selfLRLow A' P' Z' a b / 4 = 0 := by
    simpa only [u, v, sub_self, norm_zero, inner_zero_left, zero_pow (by decide : 2 ≠ 0),
      mul_zero, add_zero] using h'
  change selfLRLow A' P' Z' a b ≤ selfLRLow A P Z a b
  linarith only [h, h₀, h₁, hs u v]

end HarmonicMap
