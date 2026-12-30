module

public import HarmonicMap.SixSphere.SelfFIRows
import Mathlib.Tactic.Positivity

/-!
# The quadratic in the centered squared amplitudes

III.3D.1, `main.tex` lines 12953–12976. Extract the multiple
3.86 of the centered squares, keeping its signed pairing with
the spread, and control the error by the fourth moment.
-/

open Finset

public section

namespace HarmonicMap

/-- The central quadratic and the coefficient error in the bound for D. -/
theorem self_fi_quadratic (δ q : Fin 6 → ℝ) {v : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (hv' : v < 0.059) (hq : ∀ i, |q i| ≤ 0.65) :
    let m := Real.sqrt v
    let z := Real.sqrt (7 * v)
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let X := fun i => 3.86 * (δ i ^ 2 - 7 * v / 6)
    (∑ i, X i ^ 2) ≤ (7.63 * m * z) ^ 2 ∧
      (∑ i, (q i * δ i ^ 2) ^ 2) ≤ (1.47 * m * z) ^ 2 ∧
      ∑ i, δ i * X i = 3.86 * η * (7 * v) := by
  intro m z η X
  have hv₀ : 0 ≤ v := by
    have h : 0 ≤ ∑ i, δ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h, hv]
  have hm : m ^ 2 = v := Real.sq_sqrt hv₀
  have hz : z ^ 2 = 7 * v := Real.sq_sqrt (by positivity)
  obtain ⟨h₄, hc, _, _⟩ := self_re_eta hδ hv hv'
  refine ⟨?_, ?_, ?_⟩
  · simp only [X, mul_pow, ← mul_sum, hm, hz]
    linarith only [hc, sq_nonneg v]
  · have he (i) : (q i * δ i ^ 2) ^ 2 ≤ 0.65 ^ 2 * δ i ^ 4 := by
      rw [mul_pow, show δ i ^ 4 = (δ i ^ 2) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        (sq_le_sq.mpr ((hq i).trans (le_abs_self _))) (sq_nonneg _)
    refine (sum_le_sum fun i _ => he i).trans ?_
    rw [← mul_sum, mul_pow, mul_pow, hz, hm]
    linarith only [h₄, sq_nonneg v]
  · have he (i) : δ i * X i = 3.86 * δ i ^ 3 - 3.86 * (7 * v / 6) * δ i := by
      unfold X
      ring
    simp only [he, sum_sub_distrib, ← mul_sum, hδ, mul_zero, sub_zero]
    rcases hv₀.eq_or_lt with h | h
    · have hd (i) : δ i = 0 := by
        have hi : δ i ^ 2 ≤ 7 * v :=
          (single_le_sum (f := fun j => δ j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans_eq hv
        exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [hi, h]) (sq_nonneg _))
      simp [η, hd]
    · unfold η
      rw [mul_assoc, div_mul_cancel₀ _ (by positivity)]

end HarmonicMap
