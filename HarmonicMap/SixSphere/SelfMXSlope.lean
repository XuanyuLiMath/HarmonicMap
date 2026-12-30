module

public import HarmonicMap.Defs.SelfLP
public import HarmonicMap.SixSphere.SelfMHGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Monotonicity of the low matrices in (FI1)

III.7B.3 of `main.tex`. Both slope matrices are positive definite at
the largest diagonal deduction. A smaller deduction adds a nonnegative
multiple of the identity.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The low quadratic form increases with the parameter in all three columns. -/
theorem self_mx_slope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A P Z a b z p g q δ c : ℝ) (hq : q ≤ g) (hc : c ≤ 3)
    (h : (a = 9.9 ∧ b = 2.664 ∧ z = 21.6) ∨ (a = 7.06 ∧ b = 2.255 ∧ z = 17.99))
    (u v : E) :
    0 ≤ (selfLPA A a p g δ c - selfLPA A a p q δ c) * ‖u‖ ^ 2 +
      2 * (selfLPP P b p g δ - selfLPP P b p q δ) * ⟪u, v⟫ +
      (selfLPE Z z p g δ c - selfLPE Z z p q δ c) * ‖v‖ ^ 2 := by
  have hs : 0 ≤ (a - 3) * ‖u‖ ^ 2 + 2 * b * ⟪u, v⟫ + (z - 3) * ‖v‖ ^ 2 := by
    apply self_mh_gram
    all_goals rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num
  have hd := mul_nonneg (sub_nonneg.mpr hc) (add_nonneg (sq_nonneg ‖u‖) (sq_nonneg ‖v‖))
  unfold selfLPA selfLPP selfLPE
  linarith only [mul_nonneg (sub_nonneg.mpr hq) (add_nonneg hs hd)]

end HarmonicMap
