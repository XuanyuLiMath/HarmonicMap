module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-!
# Testing the angular quadratic matrices

III.3E.6, `main.tex` lines 13511–13563. Finite Cauchy–Schwarz
in the three strong indices, and the exact contraction on one
diagonal and one column in each row.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝕋" => Fin 6 → Fin 6 → Fin 6 → ℝ

/-- Bound a three-index pairing by a given upper bound on the coefficient norm. -/
theorem self_moment_eleven_dual (E M : 𝕋) {R : ℝ} (hr : 0 ≤ R)
    (hM : ∑ r, ∑ i, ∑ j, M r i j ^ 2 ≤ R ^ 2) :
    |∑ r, ∑ i, ∑ j, M r i j * E r i j| ≤
      R * Real.sqrt (∑ r, ∑ i, ∑ j, E r i j ^ 2) := by
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun p : Fin 6 × Fin 6 × Fin 6 => M p.1 p.2.1 p.2.2)
    (fun p => E p.1 p.2.1 p.2.2)
  simp only [Fintype.sum_prod_type] at hc
  have he : 0 ≤ ∑ r, ∑ i, ∑ j, E r i j ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, Real.sq_sqrt he]
  exact hc.trans (mul_le_mul_of_nonneg_right hM he)

/-- The first tensor contributes on the diagonal and the second in column r. -/
theorem self_moment_eleven_column (E : 𝕋) (D L : Fin 6 → Fin 6 → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (hM : ∑ r, ∑ i, ∑ j, ((if i = j then D r i else 0) + (if j = r then L r i else 0)) ^ 2 ≤
      R ^ 2) :
    |∑ r, ∑ i, (D r i * E r i i + L r i * E r i r)| ≤
      R * Real.sqrt (∑ r, ∑ i, ∑ j, E r i j ^ 2) := by
  let M := fun r i j => (if i = j then D r i else 0) + (if j = r then L r i else 0)
  have h := self_moment_eleven_dual E M hr hM
  simpa only [M, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq,
    sum_ite_eq', mem_univ, ite_true] using h

end HarmonicMap
