module

public import HarmonicMap.SixSphere.SelfMultiplierFourth
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mixed fourth moment of two centered six-vectors

III.3A.3 and III.3D.1, `main.tex` lines 12069–12094 and 12977–12994.
The same product bounds both ε and the middle term of the alignment error.
-/

open Finset

public section

namespace HarmonicMap

/-- The mixed moment controlled by the two fourth moments. -/
theorem self_re_epsilon_product {δ t : Fin 6 → ℝ}
    (hδ : ∑ i, δ i = 0) (ht : ∑ i, t i = 0) :
    ∑ i, δ i ^ 2 * t i ^ 2 ≤ 13 / 18 * (∑ i, δ i ^ 2) * ∑ i, t i ^ 2 := by
  have h₄ (d : Fin 6 → ℝ) (hd : ∑ i, d i = 0) :
      ∑ i, (d i ^ 2) ^ 2 ≤ 13 / 18 * (∑ i, d i ^ 2) ^ 2 := by
    simp only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring]
    exact (self_multiplier_fourth d hd).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  apply le_of_sq_le_sq _ (by positivity)
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => δ i ^ 2) (fun i => t i ^ 2)
  exact (hcs.trans (mul_le_mul (h₄ δ hδ) (h₄ t ht)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))).trans_eq (by ring)

end HarmonicMap
