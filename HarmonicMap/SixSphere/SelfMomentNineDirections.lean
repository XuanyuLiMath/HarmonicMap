module

public import HarmonicMap.Defs.Harmonics
public import HarmonicMap.SixSphere.SelfMomentNineRates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjacent-degree estimates for the two moment vectors

III.3E.5, `main.tex` lines 13373–13404. Bound the length of
t = 0.6b + 8v by the triangle inequality, then apply the scalar
rates of (M.9) to the lengths of the normalized vectors.
-/

open Finset

public section

namespace HarmonicMap

/-- The bounds of (M.9) with the chosen moment directions and the round eigenvalues. -/
theorem self_moment_nine_directions (b v : Fin 6 → ℝ)
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1) :
    let T := Real.sqrt (∑ i, (0.6 * b i + 8 * v i) ^ 2)
    let X := Real.sqrt (∑ i, b i ^ 2)
    let L := fun k : ℕ => (2 * (k : ℝ) + 6) * T + ((k : ℝ) - 1) * ((k : ℝ) + 7) * X / 4
    L 2 ≤ 6.62 ∧ L 3 ≤ 8.21 ∧ L 4 ≤ 9.89 ∧ L 5 ≤ 11.69 ∧
      ∀ k, 6 ≤ k → L k ≤ sphericalEigenvalue 6 k / 4 := by
  intro T X L
  let V := Real.sqrt (∑ i, v i ^ 2)
  have hx : 0 ≤ X := Real.sqrt_nonneg _
  have hv : 0 ≤ V := Real.sqrt_nonneg _
  have hX : X ^ 2 = ∑ i, b i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hV : V ^ 2 = ∑ i, v i ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have ht : T ≤ 0.6 * X + 8 * V := by
    have hc : (∑ i, b i * v i) ≤ X * V := Real.sum_mul_le_sqrt_mul_sqrt univ b v
    have he (i) : (0.6 * b i + 8 * v i) ^ 2 =
        0.36 * b i ^ 2 + 9.6 * (b i * v i) + 64 * v i ^ 2 := by ring
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    simp only [he, sum_add_distrib, ← mul_sum]
    linarith only [hX, hV, hc]
  obtain ⟨h₂, h₃, h₄, h₅, htail⟩ := self_moment_nine_rates hx hv ht (by rw [hX, hV, hn])
  refine ⟨h₂, h₃, h₄, h₅, fun k hk => (htail k hk).trans_eq ?_⟩
  unfold sphericalEigenvalue
  push_cast
  ring

end HarmonicMap
