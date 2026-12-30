module

public import HarmonicMap.Defs.SelfNO
public import HarmonicMap.SixSphere.SelfNOInputs
public import HarmonicMap.SixSphere.SelfNNDot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The ninth and higher trace modes

III.7B.6 of `main.tex`. Pair the two lowering inputs before applying
the two rows of (7B.6).
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

private theorem no_pair {a b u v K L : ℝ} (ha : |a| ≤ K) (hb : |b| ≤ 0.1203 * K)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : u + 0.1203 * v ≤ L) :
    |Real.sqrt 5 / 6| * (|a| * u + |b| * v) ≤ 0.3726781 * (K * L) := by
  have hk := (abs_nonneg _).trans ha
  refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
  · rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 5 / 6)]
    exact self_nn_scale.2
  · linarith only [mul_le_mul_of_nonneg_right ha hu, mul_le_mul_of_nonneg_right hb hv,
      mul_le_mul_of_nonneg_left hl hk]

/-- The second row of the tail bound after (FI14). -/
theorem self_no_price {p X V Y B Z W : ℝ} {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    (hr : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂)
    (hp : p ≤ 1) (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : |Y| ≤ X * V)
    (hb : |B| ≤ 0.1203 * p * X ^ 2) (hz : |Z| ≤ 0.1203 * p * X * V)
    (hw : |W| ≤ 0.1203 * p * V ^ 2) :
    selfNOPrice u₁ u₂ v₁ v₂ X V Y B Z W ≤ 2.7 * X ^ 2 + 3.2 * X * V + 0.90 * V ^ 2 := by
  have hX : |X ^ 2| ≤ X ^ 2 := (abs_of_nonneg (sq_nonneg _)).le
  have hV : |V ^ 2| ≤ V ^ 2 := (abs_of_nonneg (sq_nonneg _)).le
  have hB : |B| ≤ 0.1203 * X ^ 2 := by
    linarith only [hb, mul_le_mul_of_nonneg_right hp (sq_nonneg X)]
  have hZ : |Z| ≤ 0.1203 * (X * V) := by
    linarith only [hz, mul_le_mul_of_nonneg_right hp (mul_nonneg hx hv)]
  have hW : |W| ≤ 0.1203 * V ^ 2 := by
    linarith only [hw, mul_le_mul_of_nonneg_right hp (sq_nonneg V)]
  obtain ⟨a, b⟩ := self_no_inputs hr 3.8 21.2 63.5 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, d⟩ := self_no_inputs hr 2.1 11.6 35 (by norm_num) (by norm_num) (by norm_num)
  have h₁ := no_pair hX hB (by unfold selfNLNorm; positivity) (by unfold selfNLNorm; positivity) a
  have h₂ := no_pair hy hZ (by unfold selfNLNorm; positivity) (by unfold selfNLNorm; positivity) b
  have h₃ := no_pair hy hZ (by unfold selfNLNorm; positivity) (by unfold selfNLNorm; positivity) c
  have h₄ := no_pair hV hW (by unfold selfNLNorm; positivity) (by unfold selfNLNorm; positivity) d
  dsimp only [selfNOPrice]
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.84)]
  linarith only [h₁, h₂, h₃, h₄, hy, hX, hV, sq_nonneg X, mul_nonneg hx hv, sq_nonneg V]

end HarmonicMap
