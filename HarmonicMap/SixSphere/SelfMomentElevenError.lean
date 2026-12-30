module

public import HarmonicMap.SixSphere.SelfMomentElevenDistribution
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The centered square error in the linear source

III.3E.6, `main.tex` lines 13520–13542. Both appearances of
the centered square have the same coefficient.
-/

open Finset

public section

namespace HarmonicMap

/-- Cost of the remainder after replacing 8M by the spread term. -/
theorem self_moment_eleven_error (E : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (hs : ∀ r i j, E r i j = E r j i) (D t : Fin 6 → ℝ)
    {m ρ : ℝ} (hr : 1.052 ≤ ρ) (hD : ∑ i, D i = 0)
    (hn : ∑ i, D i ^ 2 ≤ (1.51 * m ^ 2) ^ 2) :
    let T := Real.sqrt (∑ i, t i ^ 2)
    let w := fun i => -(4 / ρ) * t i
    |1 / Real.sqrt (63 / 2) * ∑ r, ∑ i,
      (D i * w r * E r i i + (D r - D i) * w i * E r i r)| ≤
      2.1 * m ^ 2 * T * Real.sqrt (∑ r, ∑ i, ∑ j, E r i j ^ 2) := by
  intro T w
  have hT : 0 ≤ T := Real.sqrt_nonneg _
  apply self_moment_eleven_distribution E hs D w w hD (by positivity)
  have ht : 0 ≤ ∑ i, t i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) hr
  have hw : (∑ i, w i ^ 2) ≤ 3.81 ^ 2 * T ^ 2 := by
    have h : 4 / ρ ≤ 3.81 := (div_le_iff₀ hρ).mpr
      ((by norm_num : (4 : ℝ) ≤ 3.81 * 1.052).trans
        (mul_le_mul_of_nonneg_left hr (by norm_num)))
    simp only [w, mul_pow, neg_sq, ← mul_sum, T, Real.sq_sqrt ht]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) ht
  have hw₀ : 0 ≤ ∑ i, w i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine (mul_le_mul hn (add_le_add hw (mul_le_mul_of_nonneg_left hw (by norm_num)))
    (by positivity) (sq_nonneg _)).trans ?_
  apply le_of_sub_nonneg
  ring_nf
  positivity

end HarmonicMap
