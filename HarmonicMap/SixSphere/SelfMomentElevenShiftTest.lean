module

public import HarmonicMap.SixSphere.SelfMomentElevenDiagTest
import HarmonicMap.SixSphere.SelfMomentElevenIsotropic
import HarmonicMap.SixSphere.SelfMomentElevenShiftCost
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The angular-one cubic against a quadratic

III.3E.6, `main.tex` lines 13543–13563. Split the two parts
of the diagonal coefficient only after writing the full tensor
contraction in the matched axes.
-/

open Finset

public section

namespace HarmonicMap

/-- Both contributions of the angular-one center to the linear cost in Q. -/
theorem self_moment_eleven_shift_test (b v B : Fin 6 → ℝ) {o m : ℝ}
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1)
    (ho : |o| ≤ 0.107) (hm : 0 ≤ m) (hb : ∑ i, B i = 0)
    (hB : ∑ i, B i ^ 2 ≤ 6 * 0.264 ^ 2 * m ^ 2)
    (E : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (hs : ∀ r i j, E r i j = E r j i) (ht : ∀ r, (∑ i, E r i i) = 0) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let X := Real.sqrt (∑ i, b i ^ 2)
    let T := Real.sqrt (∑ i, t i ^ 2)
    let a := fun i => (o + B i) / Real.sqrt 6
    let c := (-2 / 99 * Real.sqrt (6237 / 16)) / Real.sqrt (63 / 2)
    |c * ∑ r, ∑ i, (-10 * t r * a i * E r i i +
      ((8 * t i + 9 * d i) * a r - -10 * t i * a i) * E r i r)| ≤
      (0.069 + 0.038 * m * (10 * T + 4.5 * X)) *
        Real.sqrt (∑ r, ∑ i, ∑ j, E r i j ^ 2) := by
  intro t d X T a c
  have hJ : Real.sqrt (∑ i, B i ^ 2) ^ 2 ≤ 6 * 0.264 ^ 2 * m ^ 2 := by
    rw [Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
    exact hB
  have h := self_moment_eleven_shift_cost ho hm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _) hJ (self_moment_eleven_isotropic b v hn E hs ht)
      (self_moment_eleven_diag_test b t B hb E)
  refine le_trans (le_of_eq ?_) h
  congr 2
  simp only [mul_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  dsimp only [a, d, t]
  ring

end HarmonicMap
