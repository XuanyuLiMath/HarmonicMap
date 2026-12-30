module

public import HarmonicMap.Defs.SelfNF
import Mathlib.Tactic.Linarith

/-!
# Signed weight in the component parallel to the shift

III.7D.3 of `main.tex`. The two endpoint squares bound the weight
in units of the strong mass. For its negative part we retain the sign
of the mixed moment, as in (FI24).
-/

open Set

public section

namespace HarmonicMap

/-- The degree-three and degree-five rows bound both the weight and its negative. -/
theorem self_ob_weight {X V Y k : ℝ} {w z : ℝ × ℝ × ℝ}
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : |Y| ≤ X * V) (hk : 0.33 ≤ k) (hk' : k ≤ 0.71)
    (hw : selfNFWithin w 3 15 (-29) (-1) (-26) (-8))
    (hz : selfNFWithin z (-6.5) (-0.7) (-14.5) (-4.6) (-3.2) 0.6) :
    let g := 20 * X ^ 2 + 280 * V ^ 2
    let W := (w.1 + k * z.1) * X ^ 2 + (w.2.1 + k * z.2.1) * Y +
      (w.2.2 + k * z.2.2) * V ^ 2
    W ∈ Icc (-0.36 * g) (0.834 * g) ∧
      -W ≤ max (6.5 * k - 3) 0 * X ^ 2 + 39.3 * max Y 0 + 28.3 * V ^ 2 := by
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have ha : 3 - 6.5 * k ≤ w.1 + k * z.1 := by
    linarith only [hw.1.1, mul_le_mul_of_nonneg_left hz.1.1 hk₀]
  have ha' : w.1 + k * z.1 ≤ 14.769 := by
    linarith only [hw.1.2, mul_le_mul_of_nonneg_left hz.1.2 hk₀, hk]
  have hb : -39.3 ≤ w.2.1 + k * z.2.1 := by
    linarith only [hw.2.1.1, mul_le_mul_of_nonneg_left hz.2.1.1 hk₀, hk']
  have hb' : w.2.1 + k * z.2.1 ≤ 0 := by
    linarith only [hw.2.1.2, mul_le_mul_of_nonneg_left hz.2.1.2 hk₀, hk]
  have hc : -28.3 ≤ w.2.2 + k * z.2.2 := by
    linarith only [hw.2.2.1, mul_le_mul_of_nonneg_left hz.2.2.1 hk₀, hk']
  have hc' : w.2.2 + k * z.2.2 ≤ 0 := by
    linarith only [hw.2.2.2, mul_le_mul_of_nonneg_left hz.2.2.2 hk₀, hk']
  have hY : |(w.2.1 + k * z.2.1) * Y| ≤ 39.3 * (X * V) := by
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left hy (abs_nonneg _)).trans
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hb, by linarith only [hb']⟩) (mul_nonneg hx hv)
  have h₁ := mul_le_mul_of_nonneg_right ha (sq_nonneg X)
  have h₂ := mul_le_mul_of_nonneg_right hc (sq_nonneg V)
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · linarith only [h₁, h₂, (abs_le.mp hY).1, mul_le_mul_of_nonneg_right hk' (sq_nonneg X),
      sq_nonneg (X - 3.55 * V), sq_nonneg X, sq_nonneg V]
  · linarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg X),
      mul_le_mul_of_nonneg_right hc' (sq_nonneg V), (abs_le.mp hY).2,
      sq_nonneg (X - 11 * V), sq_nonneg X, sq_nonneg V]
  · linarith only [h₁, h₂, mul_le_mul_of_nonneg_right (le_max_left (6.5 * k - 3) 0)
      (sq_nonneg X), mul_le_mul_of_nonpos_left (le_max_left Y 0) hb',
      mul_le_mul_of_nonneg_right hb (le_max_right Y 0)]

end HarmonicMap
