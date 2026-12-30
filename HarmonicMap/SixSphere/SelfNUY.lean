module

public import HarmonicMap.Defs.SelfNU
public import HarmonicMap.SixSphere.SelfNOInputs
public import HarmonicMap.SixSphere.SelfNQScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The lowering rows above degree seven

III.7B.8 of `main.tex`. Use (7B.6) on each of the two ordered
inputs. Keep the low contribution separate until the final sum.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

private theorem nu_pair {q Q r s t c X V : ℝ} (hq : 0 ≤ q) (hq' : q ≤ Q) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (ht : r + 0.1203 * s ≤ t) (hc : 0 ≤ c) (hx : 0 ≤ X) (hv : 0 ≤ V) :
    |q| * r * (c * X * V) + |q| * s * (c * 0.1203 * X * V) ≤ Q * t * (c * X * V) := by
  rw [abs_of_nonneg hq]
  have he : q * (r + 0.1203 * s) ≤ Q * t :=
    mul_le_mul hq' ht (by positivity) (hq.trans hq')
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ c * X * V by positivity)]

/-- The (7B.5) and Y contribution of the symmetric row. -/
theorem self_nu_y_r {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂)
    (X V : ℝ) (hx : 0 ≤ X) (hv : 0 ≤ V) :
    selfNULow X V +
      selfNUCost (Real.sqrt 120)⁻¹ 12.7 72.5 233 9.4 53.5 168 u₁ u₂ 0.913 X V +
      selfNUCost (Real.sqrt 120)⁻¹ 12.7 72.5 233 9.4 53.5 168 v₁ v₂ (0.913 * 0.1203) X V ≤
    selfNUQuad 4.25 4.41 1.14 X V := by
  obtain ⟨h₁, h₂⟩ := self_no_inputs hg 12.7 72.5 233 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h₃, h₄⟩ := self_no_inputs hg 9.4 53.5 168 (by norm_num) (by norm_num) (by norm_num)
  have hq := self_nq_sym_scale.2
  have hc : (0 : ℝ) ≤ 0.913 := by norm_num
  have e₁ := nu_pair (by positivity) hq (by unfold selfNLNorm; positivity)
    (by unfold selfNLNorm; positivity) h₁ hc hx hx
  have e₂ := nu_pair (by positivity) hq (by unfold selfNLNorm; positivity)
    (by unfold selfNLNorm; positivity) h₂ hc hx hv
  have e₃ := nu_pair (by positivity) hq (by unfold selfNLNorm; positivity)
    (by unfold selfNLNorm; positivity) h₃ hc hv hx
  have e₄ := nu_pair (by positivity) hq (by unfold selfNLNorm; positivity)
    (by unfold selfNLNorm; positivity) h₄ hc hv hv
  unfold selfNUCost selfNUQuad selfNULow
  linarith only [e₁, e₂, e₃, e₄, sq_nonneg X, sq_nonneg V, mul_nonneg hx hv]

/-- The (7B.5) and Y contribution of the skew row. -/
theorem self_nu_y_n {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂)
    (X V : ℝ) (hx : 0 ≤ X) (hv : 0 ≤ V) :
    0.44 * (0.708 * X * V) +
      selfNUCost (Real.sqrt 30)⁻¹ 9.75 55.5 179 6.95 39.5 125 u₁ u₂ 0.708 X V +
      selfNUCost (Real.sqrt 30)⁻¹ 9.75 55.5 179 6.95 39.5 125 v₁ v₂ (0.708 * 0.1203) X V ≤
    selfNUQuad 2.19 2.88 0.73 X V := by
  obtain ⟨h₁, h₂⟩ := self_no_inputs hg 9.75 55.5 179 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨h₃, h₄⟩ := self_no_inputs hg 6.95 39.5 125 (by norm_num) (by norm_num) (by norm_num)
  have hq := self_nq_skew_scale.2
  have hc : (0 : ℝ) ≤ 0.708 := by norm_num
  have e₁ := nu_pair (by positivity) hq (by unfold selfNLNorm; positivity)
    (by unfold selfNLNorm; positivity) h₁ hc hx hx
  have e₂ := nu_pair (by positivity) hq (by unfold selfNLNorm; positivity)
    (by unfold selfNLNorm; positivity) h₂ hc hx hv
  have e₃ := nu_pair (by positivity) hq (by unfold selfNLNorm; positivity)
    (by unfold selfNLNorm; positivity) h₃ hc hv hx
  have e₄ := nu_pair (by positivity) hq (by unfold selfNLNorm; positivity)
    (by unfold selfNLNorm; positivity) h₄ hc hv hv
  unfold selfNUCost selfNUQuad
  linarith only [e₁, e₂, e₃, e₄, sq_nonneg X, sq_nonneg V, mul_nonneg hx hv]

end HarmonicMap
