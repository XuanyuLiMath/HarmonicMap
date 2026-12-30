module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ratio of the linear mass to the mean singular value

III.3E.6, `main.tex` lines 13511–13527. Center the squared
singular values. The same sum gives the two bounds on 4s/ρ,
using the variance control of (M.6).
-/

open Finset

public section

namespace HarmonicMap

private theorem moment_eleven_ratio {s ρ ℓ N m : ℝ}
    (hs : 1 / 1.044 ≤ s) (hs' : s ≤ 1) (hr : 1.052 ≤ ρ)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hm : 0 ≤ m) (hm' : m ≤ 0.232)
    (hn : 0 ≤ N) (hn' : 1.86 ^ 2 * N ≤ 7 * m ^ 2)
    (he : 6 * ρ ^ 2 + N = s * (7 - ℓ)) :
    3.62 ≤ 4 * s / ρ ∧ 4 * s / ρ ≤ 3.77 := by
  have hs₀ : 0 ≤ s := (by norm_num : (0 : ℝ) ≤ 1 / 1.044).trans hs
  have hr₀ : 0 < ρ := lt_of_lt_of_le (by norm_num) hr
  have h₂ := pow_le_pow_left₀ hm hm' 2
  constructor
  · apply (le_div_iff₀ hr₀).mpr
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [he, hn, hs, mul_nonneg hs₀ hl,
      mul_le_mul_of_nonneg_left hs hs₀]
  · apply (div_le_iff₀ hr₀).mpr
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [he, hn', h₂, hs, mul_le_mul_of_nonneg_left hl' hs₀,
      mul_le_mul_of_nonneg_left hs' hs₀]

/-- Exact centered square formula and interval for the coefficient of the linear source. -/
theorem self_moment_eleven_ratio (M δ : Fin 6 → ℝ) {s ρ ℓ m : ℝ}
    (hs : 1 / 1.044 ≤ s) (hs' : s ≤ 1) (hr : 1.052 ≤ ρ)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hm : 0 ≤ m) (hm' : m ≤ 0.232)
    (hM : ∑ i, M i = 0) (hδ : ∑ i, δ i = 0)
    (hn : 1.86 ^ 2 * (∑ i, M i ^ 2) ≤ 7 * m ^ 2)
    (hα : ∀ i, (ρ + M i) ^ 2 = s * ((7 - ℓ) / 6 + δ i)) :
    let N := ∑ i, M i ^ 2
    let D := fun i => M i ^ 2 - N / 6
    (∑ i, D i) = 0 ∧ (∀ i, 2 * ρ * M i = s * δ i - D i) ∧
      3.62 ≤ 4 * s / ρ ∧ 4 * s / ρ ≤ 3.77 := by
  intro N D
  have he : 6 * ρ ^ 2 + N = s * (7 - ℓ) := by
    have h : (∑ i, (ρ + M i) ^ 2) = ∑ i, s * ((7 - ℓ) / 6 + δ i) :=
      sum_congr rfl (fun i _ => hα i)
    simp only [add_sq, sum_add_distrib, ← mul_sum, hM, hδ,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
    unfold N
    linarith only [h]
  refine ⟨?_, fun i => ?_, moment_eleven_ratio hs hs' hr hl hl' hm hm'
    (sum_nonneg fun _ _ => sq_nonneg _) hn he⟩
  · simp only [D, N, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · unfold D
    linarith only [he, hα i]

end HarmonicMap
