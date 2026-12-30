module

public import HarmonicMap.Defs.SelfNN
public import HarmonicMap.SixSphere.SelfNFCorners
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Three corner products and a common scale

III.7B.6 of `main.tex`. Keep the signs through each product and
apply the normalization only to their sum.
-/

open Set

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- A signed dot product with a scalar multiplier in a given interval. -/
theorem self_nn_dot {x y : 𝓡} {a b c d e f A B C D E F k l u m n : ℝ}
    (hx : selfNFWithin x a b c d e f) (hy : selfNFWithin y A B C D E F)
    (hk : k ∈ Icc l u) (p q r s t v : ℝ)
    (h₁ : selfNNRange a b A B p q) (h₂ : selfNNRange c d C D r s)
    (h₃ : selfNNRange e f E F t v) (h₄ : selfNNRange l u (p + r + t) (q + s + v) m n) :
    k * selfNJDot x y ∈ Icc m n := by
  have h₁' := self_nf_product hx.1 hy.1 h₁
  have h₂' := self_nf_product hx.2.1 hy.2.1 h₂
  have h₃' := self_nf_product hx.2.2 hy.2.2 h₃
  exact self_nf_product hk
    (show selfNJDot x y ∈ Icc (p + r + t) (q + s + v) from
      ⟨add_le_add (add_le_add h₁'.1 h₂'.1) h₃'.1, add_le_add (add_le_add h₁'.2 h₂'.2) h₃'.2⟩)
    h₄

/-- The normalization used throughout the trace row of (EV13). -/
theorem self_nn_scale : Real.sqrt 5 / 6 ∈ Icc 0.3726779 0.3726781 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    exact le_of_sq_le_sq (by rw [hs]; norm_num) (Real.sqrt_nonneg _)
  · rw [div_le_iff₀ (by norm_num)]
    exact le_of_sq_le_sq (by rw [hs]; norm_num) (by norm_num)

end HarmonicMap
