module

public import HarmonicMap.SixSphere.SelfFIRows
public import HarmonicMap.SixSphere.SelfREProduct
import HarmonicMap.SixSphere.SelfG19Block
import Mathlib.Tactic.Positivity

/-!
# The three errors in the cubic alignment

III.3D.1, `main.tex` lines 12977–12994. Use the centered fourth
moment on the first term and the mixed fourth moment on the second.
The third needs both bounds on the size of the spread.
-/

open Finset

public section

namespace HarmonicMap

/-- Norm bound for the centered squared amplitudes. -/
theorem self_fi_alignment_first (t : Fin 6 → ℝ) {L n p : ℝ} (ht : ∑ i, t i = 0)
    (hn : ∑ i, t i ^ 2 = n) (hL : |L| ≤ 15.4) (hn' : n ≤ 0.1255 * p ^ 2) :
    ∑ i, (L * (t i ^ 2 - n / 6)) ^ 2 ≤ (4.07 * (Real.sqrt n * p)) ^ 2 := by
  have hn₀ : 0 ≤ n := hn ▸ sum_nonneg fun _ _ => sq_nonneg _
  have hc := self_g_nineteen_fourth ht
  dsimp only at hc
  rw [hn] at hc
  simp only [mul_pow, ← mul_sum, Real.sq_sqrt hn₀]
  refine (mul_le_mul (sq_le_sq.mpr (hL.trans (le_abs_self _))) hc
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hn' hn₀, mul_nonneg hn₀ (sq_nonneg p)]

/-- Norm bound for the product of the two centered vectors. -/
theorem self_fi_alignment_middle (t δ : Fin 6 → ℝ) {v n p : ℝ}
    (ht : ∑ i, t i = 0) (hδ : ∑ i, δ i = 0)
    (hn : ∑ i, t i ^ 2 = n) (hv : ∑ i, δ i ^ 2 = 7 * v)
    (hm : Real.sqrt v ≤ 0.325 * p) :
    let m₂ : ℝ := 4.5 - 99 / 128 * (38 / 13)
    ∑ i, (m₂ * (t i * δ i)) ^ 2 ≤ (1.64 * (Real.sqrt n * p)) ^ 2 := by
  intro m₂
  have hn₀ : 0 ≤ n := hn ▸ sum_nonneg fun _ _ => sq_nonneg _
  have he := self_re_epsilon_product ht hδ
  rw [hn, hv] at he
  have hm' := (Real.sqrt_le_iff.mp hm).2
  simp only [mul_pow, ← mul_sum, Real.sq_sqrt hn₀]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  unfold m₂
  linarith only [mul_le_mul_of_nonneg_left hm' hn₀, mul_nonneg hn₀ (sq_nonneg p)]

/-- Norm bound for the weighted squared deviations. -/
theorem self_fi_alignment_last (a δ : Fin 6 → ℝ) {v n p : ℝ} (hδ : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (hv' : v < 0.059) (ha : ∀ i, |a i| ≤ 1.325)
    (hn : 0 ≤ n) (hm : Real.sqrt v ≤ 0.325 * p)
    (hr : Real.sqrt (7 * v) ≤ 2.43 * Real.sqrt n) :
    ∑ i, (2.660625 * (a i * δ i ^ 2)) ^ 2 ≤ (6.3 * (Real.sqrt n * p)) ^ 2 := by
  have hv₀ : 0 ≤ 7 * v := hv ▸ sum_nonneg fun _ _ => sq_nonneg _
  have he : (7 * v) ^ 2 ≤ 2.43 ^ 2 * n * (7 * (0.325 * p) ^ 2) := by
    have hh := (Real.sqrt_le_iff.mp hr).2
    rw [mul_pow, Real.sq_sqrt hn] at hh
    rw [sq (7 * v)]
    exact mul_le_mul hh (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mp hm).2 (by norm_num))
      hv₀ (by positivity)
  have ha' (i) : (a i * δ i ^ 2) ^ 2 ≤ 1.325 ^ 2 * δ i ^ 4 := by
    rw [mul_pow, show δ i ^ 4 = (δ i ^ 2) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((ha i).trans (le_abs_self _))) (sq_nonneg _)
  have ht := sum_le_sum (s := univ) fun i _ => ha' i
  rw [← mul_sum] at ht
  rw [mul_pow, mul_pow, Real.sq_sqrt hn]
  simp only [mul_pow (2.660625 : ℝ), ← mul_sum]
  linarith only [ht, (self_re_eta hδ hv hv').1, he, mul_nonneg hn (sq_nonneg p)]

end HarmonicMap
