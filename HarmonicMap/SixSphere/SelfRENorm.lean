module

public import HarmonicMap.SixSphere.SelfG19Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two norm bounds for the strong-axis spread

III.3A.2, `main.tex` lines 12069–12122. The centered squares bound
the difference of the two lengths in (RE14). The squared comparison
also applies when the centered amplitudes vanish.
-/

open Finset

public section

namespace HarmonicMap

/-- The norm comparison in (RE14), before substituting the bounds on `n`. -/
theorem self_re_norm (t δ : Fin 6 → ℝ) {v ℓ S n : ℝ} (ht : ∑ i, t i = 0)
    (hn : ∑ i, t i ^ 2 = n) (hv : ∑ i, δ i ^ 2 = 7 * v)
    (hS : S ^ 2 = 36 * ((7 - ℓ) / 6) - 6 * n)
    (hd : ∀ i, δ i = (S / 3) * t i + t i ^ 2 - n / 6) :
    let A := Real.sqrt (n / 7) * (2 * Real.sqrt ((7 - ℓ) / 6 - n / 6))
    let B := n * Real.sqrt (5 / 63)
    A - B ≤ Real.sqrt v ∧ Real.sqrt v ≤ A + B := by
  intro A B
  have hn₀ : 0 ≤ n := hn ▸ sum_nonneg fun _ _ => sq_nonneg _
  have hv₀ : 0 ≤ v := by
    have h : 0 ≤ ∑ i, δ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hv, h]
  have hy : 0 ≤ (7 - ℓ) / 6 - n / 6 := by linarith only [hS, sq_nonneg S]
  let u := fun i => S / 3 * t i
  have hu : ∑ i, u i ^ 2 = 7 * A ^ 2 := by
    simp only [u, mul_pow, ← mul_sum, hn]
    unfold A
    rw [mul_pow, mul_pow, Real.sq_sqrt hy, Real.sq_sqrt (by positivity), div_pow, hS]
    ring
  have hB : 7 * B ^ 2 = 5 / 9 * n ^ 2 := by
    unfold B
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    ring
  have hc : ∑ i, (δ i - u i) ^ 2 ≤ 7 * B ^ 2 := by
    have he (i) : δ i - u i = t i ^ 2 - n / 6 := by
      rw [hd]
      unfold u
      ring
    simp only [he, hB]
    rw [← hn]
    exact self_g_nineteen_fourth ht
  have hpair : (∑ i, δ i * u i) ≤ 7 * Real.sqrt v * A := by
    apply le_of_sq_le_sq _ (by unfold A; positivity)
    refine (sum_mul_sq_le_sq_mul_sq univ δ u).trans_eq ?_
    rw [hv, hu, mul_pow (7 * Real.sqrt v) A, mul_pow (7 : ℝ) (Real.sqrt v),
      Real.sq_sqrt hv₀]
    ring
  have he (i) : (δ i - u i) ^ 2 = δ i ^ 2 - 2 * (δ i * u i) + u i ^ 2 := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hv, hu] at hc
  have h : (Real.sqrt v - A) ^ 2 ≤ B ^ 2 := by
    linarith only [hc, hpair, Real.sq_sqrt hv₀]
  obtain ⟨h₁, h₂⟩ := abs_le_of_sq_le_sq' h (by unfold B; positivity)
  constructor <;> linarith only [h₁, h₂]

end HarmonicMap
