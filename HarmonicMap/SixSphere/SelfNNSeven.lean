module

public import HarmonicMap.SixSphere.SelfNNSevenDots
public import HarmonicMap.SixSphere.SelfNNSevenClose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Trace estimate at degree 7

III.7B.6 of `main.tex`. Use the scalar lowering coefficients for
the pure products and the matrix ones for the error.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The signed trace calculation at degree 7 in III.7B.6. -/
theorem self_nn_seven
    {x y z X V Y B Z W p : ℝ} {r s u₁ u₂ v₁ v₂ : 𝓡}
    (hp : 0 ≤ p) (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hb : |B| ≤ 0.1203 * p * X ^ 2) (hz : |Z| ≤ 0.1203 * p * X * V)
    (hw : |W| ≤ 0.1203 * p * V ^ 2)
    (hp' : p ≤ 1) (hY : |Y| ≤ X * V)
    (h₁ : x ∈ Icc (-1.766) (-1.706)) (h₂ : y ∈ Icc (-1.836) (-1.776))
    (h₃ : z ∈ Icc (-0.492) (-0.432))
    (hr : selfNFWithin r 6.046 6.058 35.339 35.389 191.82 192.1)
    (hs : selfNFWithin s 3.288 3.3 19.508 19.558 109.81 110.09)
    (hu₁ : selfNFWithin u₁ 0.013 0.05 (-0.129) (-0.08) 0.019 0.035)
    (hu₂ : selfNFWithin u₂ (-0.207) (-0.11) (-0.01) 0.006 (-0.0002) 0)
    (hv₁ : selfNFWithin v₁ (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051)
    (hv₂ : selfNFWithin v₂ 1.72 3.2 (-0.11) 0.13 (-0.024) (-0.012)) :
    |selfNNMode x y z r s u₁ u₂ v₁ v₂ X V Y B Z W| ≤
      2.2 * X ^ 2 + 3.7 * X * V + 1.5 * V ^ 2 := by
  obtain ⟨a, b, c, d, e, f, g, j⟩ := self_nn_seven_dots hr hs hu₁ hu₂ hv₁ hv₂
  refine self_nn_seven_close hp hx hv hb hz hw hp' hY ?_ ?_ ?_ ?_ ?_ ?_
  · apply abs_le.mpr
    constructor <;> linarith only [h₁.1, h₁.2, a.1, a.2]
  · apply abs_le.mpr
    constructor <;> linarith only [h₂.1, h₂.2, b.1, b.2, c.1, c.2]
  · apply abs_le.mpr
    constructor <;> linarith only [h₃.1, h₃.2, d.1, d.2]
  · rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1203), ← abs_mul]
    apply abs_le.mpr
    constructor <;> linarith only [e.1, e.2]
  · rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1203), ← abs_mul]
    apply abs_le.mpr
    constructor <;> linarith only [f.1, f.2, g.1, g.2]
  · rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.1203), ← abs_mul]
    apply abs_le.mpr
    constructor <;> linarith only [j.1, j.2]

end HarmonicMap
