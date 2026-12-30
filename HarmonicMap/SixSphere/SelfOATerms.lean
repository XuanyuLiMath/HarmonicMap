module

public import HarmonicMap.SixSphere.SelfFIAlignmentRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Nonnegativity of the uncentered alignment terms

III.7D.3 of `main.tex`. Bound the cross term
by a single quadratic form in the two deviations. The upper
bound for the centered error then uses only their total mass.
-/

open Set Finset

public section

namespace HarmonicMap

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)

/-- Each uncentered term is nonnegative and bounded by the two diagonal terms. -/
theorem self_oa_terms (t δ : ℝ) {a L : ℝ}
    (ha : 0.75 ≤ a) (ha' : a ≤ 1.325) (hl : 3 ≤ L) (hl' : L ≤ 15.4) :
    let m₂ : ℝ := 4.5 - 99 / 128 * (38 / 13)
    let B := L * t ^ 2 + m₂ * (t * δ) + 2.660625 * (a * δ ^ 2)
    0 ≤ B ∧ B ≤ 18.4 * t ^ 2 + (0.5 + 2.661 * 1.325) * δ ^ 2 := by
  intro m₂ B
  have h : m₂ ^ 2 ≤ 6 := by norm_num [m₂]
  have h₀ := mul_le_mul_of_nonneg_right h (sq_nonneg t)
  unfold B
  clear_value m₂
  constructor
  · linarith only [h₀, sq_nonneg (δ + m₂ * t), sq_nonneg δ,
      mul_le_mul_of_nonneg_right hl (sq_nonneg t), mul_le_mul_of_nonneg_right ha (sq_nonneg δ)]
  · linarith only [h₀, sq_nonneg (δ - m₂ * t), sq_nonneg δ,
      mul_le_mul_of_nonneg_right hl' (sq_nonneg t), mul_le_mul_of_nonneg_right ha' (sq_nonneg δ)]

/-- Total mass of the uncentered terms. -/
theorem self_oa_mass (a t δ : Fin 6 → ℝ) {L p v : ℝ}
    (ha : ∀ i, 0.75 ≤ a i) (ha' : ∀ i, a i ≤ 1.325)
    (hl : 3 ≤ L) (hl' : L ≤ 15.4)
    (hn : (∑ i, t i ^ 2) ≤ 0.1255 * p ^ 2)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (hm : Real.sqrt v ≤ 0.325 * p) :
    let m₂ : ℝ := 4.5 - 99 / 128 * (38 / 13)
    let B := fun i => L * t i ^ 2 + m₂ * (t i * δ i) + 2.660625 * (a i * δ i ^ 2)
    (∀ i, 0 ≤ B i) ∧ (∑ i, B i) ≤ 5.29 * p ^ 2 := by
  intro m₂ B
  have h₁ (i) := self_oa_terms (t i) (δ i) (ha i) (ha' i) hl hl'
  refine ⟨fun i => (h₁ i).1, ?_⟩
  have hv₀ : 0 ≤ v := by
    have h : 0 ≤ ∑ i, δ i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith only [h, hv]
  have h₂ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
  rw [Real.sq_sqrt hv₀] at h₂
  refine (sum_le_sum (s := univ) fun i _ => (h₁ i).2).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hv]
  linarith only [hn, h₂, sq_nonneg p]

end HarmonicMap
