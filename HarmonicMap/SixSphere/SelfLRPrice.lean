module

public import HarmonicMap.SixSphere.SelfLRFloor
public import HarmonicMap.SixSphere.SelfLRLow
import Mathlib.Tactic.Linarith

/-!
# The two sources on the low block

III.6B.3 of `main.tex`. The fixed source determines the signed
shift. The second source is tested against that shift and
charged to the two floors on the translated variable.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The exact cost and cross term for the fixed source, and the bound for the varying cost. -/
theorem self_lr_price {A P Z D L B r : ℝ} (h : selfLQBlock A P Z D L B r)
    (u v a b x y : E) :
    let m := selfLRZero A P Z u v
    let n := selfLRTwo A P Z u v
    (-selfLRLow A P Z u v) / 4 + (⟪a, m⟫ + ⟪b, n⟫) -
      (B⁻¹ * ‖a‖ ^ 2 + L⁻¹ * ‖b‖ ^ 2) / 4 ≤
    A * ‖x‖ ^ 2 + 2 * P * ⟪x, y⟫ + Z * ‖y‖ ^ 2 +
      (⟪u, x⟫ + ⟪v, y⟫) + (⟪a, x⟫ + ⟪b, y⟫) := by
  intro m n
  obtain ⟨hl, -, -, he, -⟩ := self_lq_block h
  have hz := hl.trans h.2.2.2.2.1
  have ha : 0 < A - P ^ 2 / Z := sub_pos.mpr ((div_lt_iff₀ hz).mpr (sub_pos.mp he))
  have hf := self_lr_floor h (x - m) (y - n)
  have hm := self_lr_shift h.1 a x m
  have hn := self_lr_shift hl b y n
  dsimp only [m, n] at hf hm hn ⊢
  linarith only [self_lr_low hz ha u v x y, hf, hm, hn]

/-- The fourth coefficient has the exact weight D for the fixed source. -/
theorem self_lr_four {L D : ℝ} (hl : 0 < L) (hd : L ≤ D) (u v x : E) :
    -(‖u‖ ^ 2 / D) / 4 + ⟪v, selfLRFour D u⟫ - L⁻¹ * ‖v‖ ^ 2 / 4 ≤
      D * ‖x‖ ^ 2 + ⟪u, x⟫ + ⟪v, x⟫ := by
  have h := self_lr_square (hl.trans_le hd) u x
  have hw := mul_le_mul_of_nonneg_right hd (sq_nonneg ‖x - selfLRFour D u‖)
  linarith only [h, hw, self_lr_shift hl v x (selfLRFour D u)]

end HarmonicMap
