module

public import HarmonicMap.SixSphere.SelfNNFiveDots
public import HarmonicMap.SixSphere.SelfNNClose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Trace estimate at degree 5

III.7B.6 of `main.tex`. Use the scalar lowering coefficients for
the pure products and the matrix ones for the error.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- The signed trace calculation at degree 5 in III.7B.6. -/
theorem self_nn_five
    {x y z X V Y B Z W p : ℝ} {r s u₁ u₂ v₁ v₂ : 𝓡}
    (hp : 0 ≤ p) (hx : 0 ≤ X) (hv : 0 ≤ V)
    (hb : |B| ≤ 0.1203 * p * X ^ 2) (hz : |Z| ≤ 0.1203 * p * X * V)
    (hw : |W| ≤ 0.1203 * p * V ^ 2)
    (h₁ : x ∈ Icc (-0.04) 0.96) (h₂ : y ∈ Icc (-10.72) (-9.72))
    (h₃ : z ∈ Icc (-1.97) (-0.97))
    (hr : selfNFWithin r 13.84 14.24 163.72 164.12 105.86 106.26)
    (hs : selfNFWithin s 7.63 8.03 89.78 90.18 39.7 40.1)
    (hu₁ : selfNFWithin u₁ 0.013 0.05 (-0.129) (-0.08) 0.019 0.035)
    (hu₂ : selfNFWithin u₂ (-0.207) (-0.11) (-0.01) 0.006 (-0.0002) 0)
    (hv₁ : selfNFWithin v₁ (-1.07) (-0.57) (-0.06) 0.02 0.028 0.051)
    (hv₂ : selfNFWithin v₂ 1.72 3.2 (-0.11) 0.13 (-0.024) (-0.012)) :
    selfNNEstimate p X V Y (selfNNMode x y z r s u₁ u₂ v₁ v₂ X V Y B Z W)
      (-7.3) (-2.3) (-15.3) (-9.7) 1.1 3.3 2.8 1.9 := by
  obtain ⟨a, b, c, d, e, f, g, j⟩ := self_nn_five_dots hr hs hu₁ hu₂ hv₁ hv₂
  refine self_nn_close hp hx hv hb hz hw ?_ ?_ ?_ ?_ ?_ ?_
  · constructor <;> linarith only [h₁.1, h₁.2, a.1, a.2]
  · constructor <;> linarith only [h₂.1, h₂.2, b.1, b.2, c.1, c.2]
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
