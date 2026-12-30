module

public import HarmonicMap.Defs.SelfNG
public import HarmonicMap.Defs.SelfNL
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted inputs for the radial remainder

III.7B.6 of `main.tex`. Bound each entry in (7B.6) by taking the largest
absolute endpoint in each of the two intervals from (FI13).
-/

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

private theorem no_input_entry {x y l u m v A : ℝ} (hx : x ∈ Set.Icc l u)
    (hy : y ∈ Set.Icc m v) (h : max (-l) u + 0.1203 * max (-m) v ≤ A) :
    |x| + 0.1203 * |y| ≤ A := by
  have bound {z a b : ℝ} (hz : z ∈ Set.Icc a b) : |z| ≤ max (-a) b :=
    abs_le'.mpr ⟨hz.2.trans (le_max_right _ _), (neg_le_neg hz.1).trans (le_max_left _ _)⟩
  exact (add_le_add (bound hx)
    (mul_le_mul_of_nonneg_left (bound hy) (show (0 : ℝ) ≤ 0.1203 by norm_num))).trans h

private theorem no_input_weighted {u v : 𝓡} {A B C a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : |u.1| + 0.1203 * |v.1| ≤ A) (h₂ : |u.2.1| + 0.1203 * |v.2.1| ≤ B)
    (h₃ : |u.2.2| + 0.1203 * |v.2.2| ≤ C) :
    selfNLNorm a b c u + 0.1203 * selfNLNorm a b c v ≤ A * a + B * b + C * c := by
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add (mul_le_mul_of_nonneg_right h₁ ha)
    (mul_le_mul_of_nonneg_right h₂ hb)) (mul_le_mul_of_nonneg_right h₃ hc))
  unfold selfNLNorm
  ring

/-- Both rows of (7B.6) tested against arbitrary nonnegative column weights. -/
theorem self_no_inputs {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    (hr : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂) :
    ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
      selfNLNorm a b c u₁ + 0.1203 * selfNLNorm a b c v₁ ≤
        0.179 * a + 0.137 * b + 0.0412 * c ∧
      selfNLNorm a b c u₂ + 0.1203 * selfNLNorm a b c v₂ ≤
        0.593 * a + 0.0257 * b + 0.0031 * c := by
  obtain ⟨u, U, v, V, -⟩ := hr
  intro a b c ha hb hc
  constructor
  · exact no_input_weighted ha hb hc
      (no_input_entry u.1 v.1 (by norm_num [max_def]))
      (no_input_entry u.2.1 v.2.1 (by norm_num [max_def]))
      (no_input_entry u.2.2 v.2.2 (by norm_num [max_def]))
  · exact no_input_weighted ha hb hc
      (no_input_entry U.1 V.1 (by norm_num [max_def]))
      (no_input_entry U.2.1 V.2.1 (by norm_num [max_def]))
      (no_input_entry U.2.2 V.2.2 (by norm_num [max_def]))

end HarmonicMap
