module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# The signs of the constant lowering entry

III.7B.3 of `main.tex`. The ratio lies in the clipped interval.
The scalar and matrix parts have opposite signs on both vectors.
-/

public section

namespace HarmonicMap

open Set

/-- Ranges of a, c, d and f before taking the diagonal maximum. -/
theorem self_nc_bounds {x y z w X Y Z W q : ℝ}
    (hx : x ∈ Icc (-2.505) (-2.443)) (hy : y ∈ Icc 19.97 20.6)
    (hz : z ∈ Icc 12.45 12.53) (hw : w ∈ Icc (-0.14) 0)
    (hX : X ∈ Icc 63.99 64.59) (hY : Y ∈ Icc 1.13 1.73)
    (hZ : Z ∈ Icc (-193.82) (-193.22)) (hW : W ∈ Icc 5.16 5.76)
    (hq : -0.0455 ≤ q) (hq' : q ≤ 0) :
    -(x - q * y) ∈ Icc 1.5057 2.505 ∧ z - q * w ∈ Icc 12.44 12.53 ∧
    X - q * Y ∈ Icc 63.99 64.669 ∧ -(Z - q * W) ∈ Icc 192.95 193.82 := by
  have h := neg_nonneg.mpr hq'
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith only [hx.2, hq, mul_le_mul_of_nonneg_left hy.2 h]
  · linarith only [hx.1, hq', mul_le_mul_of_nonneg_left hy.1 h]
  · linarith only [hz.1, hq, mul_le_mul_of_nonneg_left hw.1 h]
  · linarith only [hz.2, mul_le_mul_of_nonneg_left hw.2 h]
  · linarith only [hX.1, hq', mul_le_mul_of_nonneg_left hY.1 h]
  · linarith only [hX.2, hq, mul_le_mul_of_nonneg_left hY.2 h]
  · linarith only [hZ.2, hq, mul_le_mul_of_nonneg_left hW.2 h]
  · linarith only [hZ.1, hq', mul_le_mul_of_nonneg_left hW.1 h]

end HarmonicMap
