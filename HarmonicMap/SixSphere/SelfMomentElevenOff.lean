module

public import HarmonicMap.SixSphere.SelfMomentElevenDual
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Orthogonal diagonal and off-diagonal contractions

III.3E.6, `main.tex` lines 13511–13539. A column with zero
diagonal has half its squared norm after symmetrization. Its
projection is orthogonal to every diagonal matrix.
-/

open Finset

public section

namespace HarmonicMap

private theorem moment_eleven_off_row (D L : Fin 6 → ℝ) (r : Fin 6) (hz : L r = 0) :
    ∃ P : Fin 6 → Fin 6 → ℝ,
      (∀ A : Fin 6 → Fin 6 → ℝ, (∀ i j, A i j = A j i) →
        (∑ i, ∑ j, P i j * A i j) = ∑ i, (D i * A i i + L i * A i r)) ∧
      (∑ i, ∑ j, P i j ^ 2) = (∑ i, D i ^ 2) + 1 / 2 * (∑ i, L i ^ 2) := by
  let P := fun i j => (if i = j then D i else 0) +
    (if r = j then 1 / 2 * L i else 0) + (if r = i then 1 / 2 * L j else 0)
  have hp (A : Fin 6 → Fin 6 → ℝ) (hs : ∀ i j, A i j = A j i) :
      (∑ i, ∑ j, P i j * A i j) = ∑ i, (D i * A i i + L i * A i r) := by
    have h₂ : (∑ i, ∑ j, (if r = i then 1 / 2 * L j else 0) * A i j) =
        1 / 2 * ∑ i, L i * A i r := by
      rw [sum_comm]
      simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hs r i, mul_assoc]
    simp only [P, add_mul, sum_add_distrib, h₂]
    simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_assoc, ← mul_sum]
    ring
  have hs (i j) : P i j = P j i := by
    by_cases hij : i = j
    · subst j
      rfl
    · simp only [P, ite_eq_right hij, ite_eq_right (Ne.symm hij), zero_add, add_comm]
  have hd (i) : D i * P i i + L i * P i r = D i ^ 2 + 1 / 2 * L i ^ 2 := by
    by_cases hi : r = i
    · subst i
      simp only [P, ite_true, hz]
      ring
    · simp only [P, ite_true, ite_eq_right hi, ite_eq_right (Ne.symm hi)]
      ring
  refine ⟨P, hp, ?_⟩
  have h := hp P hs
  simp only [← sq, hd, sum_add_distrib, ← mul_sum] at h
  exact h

/-- Dual norm bound retaining half the column energy. -/
theorem self_moment_eleven_off (E : Fin 6 → Fin 6 → Fin 6 → ℝ)
    (hs : ∀ r i j, E r i j = E r j i) (D L : Fin 6 → Fin 6 → ℝ)
    (hz : ∀ r, L r r = 0) {R : ℝ} (hr : 0 ≤ R)
    (hn : (∑ r, ∑ i, D r i ^ 2) + 1 / 2 * (∑ r, ∑ i, L r i ^ 2) ≤ R ^ 2) :
    |∑ r, ∑ i, (D r i * E r i i + L r i * E r i r)| ≤
      R * Real.sqrt (∑ r, ∑ i, ∑ j, E r i j ^ 2) := by
  choose P hp hP using fun r => moment_eleven_off_row (D r) (L r) r (hz r)
  have he : (∑ r, ∑ i, ∑ j, P r i j * E r i j) =
      ∑ r, ∑ i, (D r i * E r i i + L r i * E r i r) :=
    sum_congr rfl fun r _ => hp r (E r) (hs r)
  rw [← he]
  apply self_moment_eleven_dual E P hr
  simpa only [hP, sum_add_distrib, ← mul_sum] using hn

end HarmonicMap
