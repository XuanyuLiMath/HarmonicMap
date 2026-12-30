module

public import HarmonicMap.Defs.SelfNU
public import HarmonicMap.Defs.SelfNG
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Higher radial costs for the J and K inputs

III.7B.8 of `main.tex`. Apply the absolute endpoints of (FI13) to
the four ordered products contributing to each column above degree seven.
-/

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

private theorem nu_norm_bound {u : 𝓡} {a b c d e f : ℝ}
    (hu : selfNFWithin u a b c d e f) {l m n : ℝ}
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    selfNLNorm l m n u ≤ max (-a) b * l + max (-c) d * m + max (-e) f * n := by
  have bound {z x y : ℝ} (hz : z ∈ Set.Icc x y) : |z| ≤ max (-x) y :=
    abs_le'.mpr ⟨hz.2.trans (le_max_right _ _), (neg_le_neg hz.1).trans (le_max_left _ _)⟩
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right (bound hu.1) hl)
    (mul_le_mul_of_nonneg_right (bound hu.2.1) hm)) (mul_le_mul_of_nonneg_right (bound hu.2.2) hn)

private theorem nu_cost_bound {u v : 𝓡} {a b c d e f A B C D E F : ℝ}
    (hu : selfNFWithin u a b c d e f) (hv : selfNFWithin v A B C D E F)
    {X V : ℝ} (hX : 0 ≤ X) (hV : 0 ≤ V) (l m n i j k q : ℝ)
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hk : 0 ≤ k) (hq : 0 ≤ q) :
    selfNUCost 1 l m n i j k u v q X V ≤
      (max (-a) b * l + max (-c) d * m + max (-e) f * n) * (q * X * X) +
      (max (-A) B * l + max (-C) D * m + max (-E) F * n) * (q * X * V) +
      (max (-a) b * i + max (-c) d * j + max (-e) f * k) * (q * V * X) +
      (max (-A) B * i + max (-C) D * j + max (-E) F * k) * (q * V * V) := by
  simp only [selfNUCost, abs_one, one_mul]
  have hx := mul_nonneg hq hX
  have hy := mul_nonneg hq hV
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (nu_norm_bound hu hl hm hn) (mul_nonneg hx hX))
    (mul_le_mul_of_nonneg_right (nu_norm_bound hv hl hm hn) (mul_nonneg hx hV)))
    (mul_le_mul_of_nonneg_right (nu_norm_bound hu hi hj hk) (mul_nonneg hy hX)))
    (mul_le_mul_of_nonneg_right (nu_norm_bound hv hi hj hk) (mul_nonneg hy hV))

/-- The A contribution to the symmetric remainder. -/
theorem self_nu_cost_a {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂) (X V : ℝ) (hx : 0 ≤ X) (hv : 0 ≤ V) :
    selfNUCost 1 0.83 4.15 7.2 0.39 2.36 9.15 j₁ j₂ 0.0248 X V ≤
      selfNUQuad 0.23 0.29 0.08 X V := by
  obtain ⟨-, -, -, -, h₁, h₂, -⟩ := hg
  refine (nu_cost_bound h₁ h₂ hx hv 0.83 4.15 7.2 0.39 2.36 9.15 0.0248
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).trans ?_
  norm_num [max_def, selfNUQuad]
  linarith only [sq_nonneg X, mul_nonneg hx hv, sq_nonneg V]

/-- The B contribution to the symmetric remainder. -/
theorem self_nu_cost_b {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂) (X V : ℝ) (hx : 0 ≤ X) (hv : 0 ≤ V) :
    selfNUCost 1 5.3 30 94 3.3 18.5 57 k₁ k₂ 0.0055 X V ≤
      selfNUQuad 0.17 0.29 0.12 X V := by
  obtain ⟨-, -, -, -, -, -, h₁, h₂⟩ := hg
  refine (nu_cost_bound h₁ h₂ hx hv 5.3 30 94 3.3 18.5 57 0.0055
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).trans ?_
  norm_num [max_def, selfNUQuad]
  linarith only [sq_nonneg X, mul_nonneg hx hv, sq_nonneg V]

/-- The D contribution to the skew remainder. -/
theorem self_nu_cost_d {u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ : 𝓡}
    (hg : selfNGRanges u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂) (X V : ℝ) (hx : 0 ≤ X) (hv : 0 ≤ V) :
    selfNUCost 1 2.3 12.7 34.8 0.84 4.6 12.8 k₁ k₂ 0.013 X V ≤
      selfNUQuad 0.16 0.24 0.07 X V := by
  obtain ⟨-, -, -, -, -, -, h₁, h₂⟩ := hg
  refine (nu_cost_bound h₁ h₂ hx hv 2.3 12.7 34.8 0.84 4.6 12.8 0.013
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).trans ?_
  norm_num [max_def, selfNUQuad]
  linarith only [sq_nonneg X, mul_nonneg hx hv, sq_nonneg V]

end HarmonicMap
