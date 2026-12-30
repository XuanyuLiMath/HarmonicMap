module

public import HarmonicMap.SixSphere.SelfFIRows
import HarmonicMap.SixSphere.SelfG19Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Small terms in the trace-free cubic forcing

III.3D.1, `main.tex` lines 12950–12966. The centered fourth moment
bounds the first array, while the lower bound on each axis controls
the second. Neither estimate requires positive spread.
-/

open Finset

public section

namespace HarmonicMap

/-- The two residual arrays together cost at most 0.053 times the deviation norm. -/
theorem self_fi_residual_small (a t δ : Fin 6 → ℝ) {A n v m₀ : ℝ}
    (ht : ∑ i, t i = 0) (hn : ∑ i, t i ^ 2 = n) (hv : ∑ i, δ i ^ 2 = 7 * v)
    (ha : ∀ i, 0.75 ≤ a i) (hA : 1.0625 ≤ A) (hm : |m₀| ≤ 0.38)
    (hn' : n ≤ 0.1255) (hr : 1.86 * Real.sqrt n ≤ Real.sqrt (7 * v)) :
    let m₂ : ℝ := 4.5 - 99 / 128 * (38 / 13)
    (∑ i, (m₀ / (2 * A) * (t i ^ 2 - n / 6) + (m₂ * n / (6 * (a i + A))) * δ i) ^ 2) ≤
      (0.053 * Real.sqrt (7 * v)) ^ 2 := by
  intro m₂
  have hn₀ : 0 ≤ n := hn ▸ sum_nonneg fun _ _ => sq_nonneg _
  have hv₀ : 0 ≤ 7 * v := hv ▸ sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : |m₀ / (2 * A)| ≤ 0.18 := by
    have hp : 0 < 2 * A := by linarith only [hA]
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith only [hm, hA]
  have h₂ (i) : |m₂ * n / (6 * (a i + A))| ≤ 0.026 := by
    have hp : 0 < 6 * (a i + A) := by linarith only [ha i, hA]
    have hm₂ : 0 ≤ m₂ := by norm_num [m₂]
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hm₂ hn₀) hp.le), div_le_iff₀ hp]
    unfold m₂
    linarith only [hn', ha i, hA]
  have h₃ : (∑ i, (t i ^ 2 - n / 6) ^ 2) ≤ (0.144 * Real.sqrt (7 * v)) ^ 2 := by
    have h := self_g_nineteen_fourth ht
    simp only [hn] at h
    have hs := pow_le_pow_left₀ (by positivity) hr 2
    rw [mul_pow, Real.sq_sqrt hn₀, Real.sq_sqrt hv₀] at hs
    rw [mul_pow, Real.sq_sqrt hv₀]
    linarith only [h, hs, hn₀, mul_le_mul_of_nonneg_left hn' hn₀]
  have h₄ : (∑ i, δ i ^ 2) ≤ Real.sqrt (7 * v) ^ 2 := by
    rw [Real.sq_sqrt hv₀, hv]
  have hf := self_fi_mul (fun _ => m₀ / (2 * A)) (fun i => t i ^ 2 - n / 6)
    (fun _ => h₁) h₃
  have hg := self_fi_mul (fun i => m₂ * n / (6 * (a i + A))) δ h₂ h₄
  refine (self_fi_add _ _ (by positivity) (by positivity) hf hg).trans ?_
  apply pow_le_pow_left₀ (by positivity) _ 2
  linarith only [Real.sqrt_nonneg (7 * v)]

end HarmonicMap
