module

public import HarmonicMap.SixSphere.SelfMomentElevenDual
public import HarmonicMap.SixSphere.SelfMomentElevenDiag
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Traceless angular-one shift tested against the strong quadratic

III.3E.6, `main.tex` lines 13539–13564. Use the column
contraction for the skew and 8t terms together, then charge the
remaining scalar term in the same tensor norm.
-/

open Finset

public section

namespace HarmonicMap

/-- The angular multiplier on the traceless shift B, in unscaled matrix entries. -/
theorem self_moment_eleven_diag_test (b t B : Fin 6 → ℝ) (hb : ∑ i, B i = 0)
    (E : Fin 6 → Fin 6 → Fin 6 → ℝ) :
    let d := fun i => -0.5 * b i
    let X := Real.sqrt (∑ i, b i ^ 2)
    let T := Real.sqrt (∑ i, t i ^ 2)
    let J := Real.sqrt (∑ i, B i ^ 2)
    let Q := Real.sqrt (∑ r, ∑ i, ∑ j, E r i j ^ 2)
    |∑ r, ∑ i, (-10 * t r * B i * E r i i +
      ((8 * t i + 9 * d i) * B r - -10 * t i * B i) * E r i r)| ≤
      (20 * T + 4.5 * X) * J * Q := by
  intro d X T J Q
  let D := fun r i => -10 * t r * B i
  let L := fun r i => 8 * t i * B r + 10 * t i * B i
  let P := fun r i => -4.5 * b i * B r
  have hB : 0 ≤ ∑ i, B i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have ht : 0 ≤ ∑ i, t i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb' : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : |∑ r, ∑ i, (D r i * E r i i + L r i * E r i r)| ≤ (20 * T * J) * Q := by
    apply self_moment_eleven_column E D L (by unfold T J; positivity)
    unfold T J
    rw [mul_pow, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hB]
    norm_num
    exact self_moment_eleven_diag t B hb
  have h₂ : |∑ r, ∑ i, P r i * E r i r| ≤ (4.5 * X * J) * Q := by
    have h := self_moment_eleven_column E (fun _ _ => 0) P
      (R := 4.5 * X * J) (by unfold X J; positivity)
    simp only [zero_mul, zero_add] at h
    apply h
    have hp (r i) : (∑ j : Fin 6, (if j = r then P r i else 0) ^ 2) =
        (4.5 : ℝ) ^ 2 * (b i ^ 2 * B r ^ 2) := by
      simp only [ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_ite_eq',
        mem_univ, ite_true, P]
      ring
    unfold X J
    simp only [ite_self, zero_add, hp, ← mul_sum, ← sum_mul]
    rw [mul_pow, mul_pow, Real.sq_sqrt hb', Real.sq_sqrt hB]
    exact le_of_eq (by ring)
  have he (r i) : -10 * t r * B i * E r i i +
      ((8 * t i + 9 * d i) * B r - -10 * t i * B i) * E r i r =
      (D r i * E r i i + L r i * E r i r) + P r i * E r i r := by
    unfold D L P d
    ring
  simp only [he, sum_add_distrib] at h₁ ⊢
  rw [add_mul, add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end HarmonicMap
