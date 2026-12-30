module

public import HarmonicMap.SixSphere.SelfFinalPositive
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rectangles and the coordinates

III.8.5 and III.8.6 of `main.tex`: the formulas for the piecewise functions on each rectangle, the
rectangle that contains a point, and the normalized coordinates `x`, `z`.
-/

public section

namespace HarmonicMap

/-- The formulas for the functions of `p` on each of the five intervals. -/
theorem finalBox_p {i j : ℕ} (hi : i < 5) {p : ℝ} (h : (finalP i : ℝ) ≤ p)
    (h' : p ≤ (finalP (i + 1) : ℝ)) :
    let X := finalBox i j 0 0
    let c : ℝ := X.c₀ + X.c₁ * p
    let d : ℝ := X.d₀ + X.d₁ * p
    (((p ≤ 0.315 ∧ c = 0.1311) ∨ (0.315 ≤ p ∧ p ≤ 0.90 ∧ c = 0.172 - 0.130 * p) ∨
        (0.90 ≤ p ∧ c = 0.109 - 0.060 * p)) ∧
      ((p ≤ 0.75 ∧ d = 0.0039 + 0.0127 * p) ∨ (0.75 ≤ p ∧ d = 0.013))) ∧
      1 + 0.43 * min p 0.75 = X.t₀ + X.t₁ * p ∧ 0 ≤ d ∧ d ≤ 0.02 ∧
      0.954 - 0.228 * p ^ 2 ≤ X.b₀ + X.b₁ * p ∧ (X.b₀ + X.b₁ * p : ℝ) ≤ 0.954 ∧
      0.762 ≤ (X.b₀ + X.b₁ * p : ℝ) := by
  have hq := sq_nonneg (p - 0.614)
  have hq' := sq_nonneg p
  interval_cases i <;> norm_num [finalP] at h h'
  · refine ⟨⟨Or.inl ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | linarith only [h, h']
      | (norm_num [finalBox]; done)
      | (norm_num [finalBox]; linarith only [h, h', hq, hq'])
  · refine ⟨⟨Or.inr (Or.inl ⟨?_, ?_, ?_⟩), Or.inl ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | linarith only [h, h']
      | (norm_num [finalBox]; done)
      | (norm_num [finalBox]; linarith only [h, h', hq, hq'])
  · refine ⟨⟨Or.inr (Or.inl ⟨?_, ?_, ?_⟩), Or.inl ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | linarith only [h, h']
      | (norm_num [finalBox]; done)
      | (norm_num [finalBox]; linarith only [h, h', hq, hq'])
  · refine ⟨⟨Or.inr (Or.inl ⟨?_, ?_, ?_⟩), Or.inr ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | linarith only [h, h']
      | (norm_num [finalBox]; done)
      | (norm_num [finalBox]; linarith only [h, h', hq, hq'])
      | (rw [min_eq_right (by linarith only [h])]; norm_num [finalBox])
  · refine ⟨⟨Or.inr (Or.inr ⟨?_, ?_⟩), Or.inr ⟨?_, ?_⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals first
      | linarith only [h, h']
      | (norm_num [finalBox]; done)
      | (norm_num [finalBox]; linarith only [h, h', hq, hq'])
      | (rw [min_eq_right (by linarith only [h])]; norm_num [finalBox])

/-- The formulas for the functions of `g` on each of the six intervals. -/
theorem finalBox_g {i j : ℕ} (hj : j < 6) {g : ℝ} (h : (finalG j : ℝ) ≤ g)
    (h' : g ≤ (finalG (j + 1) : ℝ)) :
    let X := finalBox i j 0 0
    ((g ≤ 0.50 ∧ (X.e₁ : ℝ) = 0.046 ∧ (X.e₂ : ℝ) = 0.090) ∨
        (g ≤ 1 ∧ (X.e₁ : ℝ) = 0.048 ∧ (X.e₂ : ℝ) = 0.066) ∨
        (g ≤ 5 / 3 ∧ (X.e₁ : ℝ) = 0.044 ∧ (X.e₂ : ℝ) = 0.052)) ∧
      min g 0.70 = X.q₀ + X.q₁ * g ∧ min g 1 = X.h₀ + X.h₁ * g ∧ 0 ≤ (X.e₂ : ℝ) := by
  interval_cases j <;> norm_num [finalG] at h h'
  · refine ⟨Or.inl ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals first
      | linarith only [h, h']
      | (norm_num [finalBox]; done)
      | (rw [min_eq_left (by linarith only [h'])]; norm_num [finalBox])
  · refine ⟨Or.inl ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals first
      | linarith only [h, h']
      | (norm_num [finalBox]; done)
      | (rw [min_eq_left (by linarith only [h'])]; norm_num [finalBox])
  · refine ⟨Or.inl ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    all_goals first
      | linarith only [h, h']
      | (norm_num [finalBox]; done)
      | (rw [min_eq_left (by linarith only [h'])]; norm_num [finalBox])
  · refine ⟨Or.inr (Or.inl ⟨?_, ?_, ?_⟩), ?_, ?_, ?_⟩
    all_goals first
      | linarith only [h, h']
      | (norm_num [finalBox]; done)
      | (rw [min_eq_left (by linarith only [h'])]; norm_num [finalBox])
  · refine ⟨Or.inr (Or.inl ⟨?_, ?_, ?_⟩), ?_, ?_, ?_⟩
    all_goals first
      | linarith only [h, h']
      | (norm_num [finalBox]; done)
      | (rw [min_eq_right (by linarith only [h])]; norm_num [finalBox])
      | (rw [min_eq_left (by linarith only [h'])]; norm_num [finalBox])
  · refine ⟨Or.inr (Or.inr ⟨?_, ?_, ?_⟩), ?_, ?_, ?_⟩
    all_goals first
      | linarith only [h, h']
      | (norm_num [finalBox]; done)
      | (rw [min_eq_right (by linarith only [h])]; norm_num [finalBox])

/-- The multipliers (8.12) are nonnegative and increase by at most one from `L = 0` to `L = 1`. -/
theorem finalK_bounds : ∀ i < 5, ∀ j < 6, 0 ≤ finalK i j 0 ∧ finalK i j 0 ≤ finalK i j 1 ∧
    finalK i j 1 ≤ finalK i j 0 + 1 := by
  decide +kernel

/-- The interval that contains a value of `p`. -/
theorem exists_finalP {p : ℝ} (h : 0 ≤ p) (h' : p ≤ 1) :
    ∃ i < 5, (finalP i : ℝ) ≤ p ∧ p ≤ (finalP (i + 1) : ℝ) := by
  rcases le_total p (63 / 200) with h₁ | h₁
  · exact ⟨0, by norm_num, by norm_num [finalP]; exact h, by norm_num [finalP]; linarith only [h₁]⟩
  rcases le_total p (1 / 2) with h₂ | h₂
  · exact ⟨1, by norm_num, by norm_num [finalP]; linarith only [h₁],
      by norm_num [finalP]; linarith only [h₂]⟩
  rcases le_total p (3 / 4) with h₃ | h₃
  · exact ⟨2, by norm_num, by norm_num [finalP]; linarith only [h₂],
      by norm_num [finalP]; linarith only [h₃]⟩
  rcases le_total p (9 / 10) with h₄ | h₄
  · exact ⟨3, by norm_num, by norm_num [finalP]; linarith only [h₃],
      by norm_num [finalP]; linarith only [h₄]⟩
  · exact ⟨4, by norm_num, by norm_num [finalP]; linarith only [h₄],
      by norm_num [finalP]; linarith only [h']⟩

/-- The interval that contains a value of `g`. -/
theorem exists_finalG {g : ℝ} (h : 0 ≤ g) (h' : g ≤ 5 / 3) :
    ∃ j < 6, (finalG j : ℝ) ≤ g ∧ g ≤ (finalG (j + 1) : ℝ) := by
  rcases le_total g (3 / 25) with h₁ | h₁
  · exact ⟨0, by norm_num, by norm_num [finalG]; exact h, by norm_num [finalG]; linarith only [h₁]⟩
  rcases le_total g (3 / 10) with h₂ | h₂
  · exact ⟨1, by norm_num, by norm_num [finalG]; linarith only [h₁],
      by norm_num [finalG]; linarith only [h₂]⟩
  rcases le_total g (1 / 2) with h₃ | h₃
  · exact ⟨2, by norm_num, by norm_num [finalG]; linarith only [h₂],
      by norm_num [finalG]; linarith only [h₃]⟩
  rcases le_total g (7 / 10) with h₄ | h₄
  · exact ⟨3, by norm_num, by norm_num [finalG]; linarith only [h₃],
      by norm_num [finalG]; linarith only [h₄]⟩
  rcases le_total g 1 with h₅ | h₅
  · exact ⟨4, by norm_num, by norm_num [finalG]; linarith only [h₄],
      by norm_num [finalG]; linarith only [h₅]⟩
  · exact ⟨5, by norm_num, by norm_num [finalG]; linarith only [h₅],
      by norm_num [finalG]; linarith only [h']⟩

/-- A point of an interval as an average of the two ends. -/
theorem exists_average {a b x : ℝ} (hab : a < b) (h : a ≤ x) (h' : x ≤ b) :
    ∃ u : ℝ, 0 ≤ u ∧ u ≤ 1 ∧ x = u * a + (1 - u) * b := by
  have hd : 0 < b - a := sub_pos.mpr hab
  refine ⟨(b - x) / (b - a), div_nonneg (sub_nonneg.mpr h') hd.le,
    (div_le_one hd).mpr (by linarith only [h]), ?_⟩
  field_simp
  ring

/-- The normalized coordinates in III.8.6. -/
theorem exists_final_coordinates {g X V : ℝ} (hX : 0 ≤ X) (hV : 0 ≤ V)
    (hg : g = 20 * X ^ 2 + 280 * V ^ 2) :
    ∃ x z : ℝ, 0 ≤ x ∧ 0 ≤ z ∧ 20 * x ^ 2 + 280 * z ^ 2 = 1 ∧ X ^ 2 = g * x ^ 2 ∧
      X * V = g * (x * z) ∧ V ^ 2 = g * z ^ 2 := by
  have hg₀ : 0 ≤ g := by rw [hg]; positivity
  rcases hg₀.eq_or_lt with h | h
  · have h₁ : X ^ 2 = 0 := by linarith only [hg, h, sq_nonneg X, sq_nonneg V]
    have h₂ : V ^ 2 = 0 := by linarith only [hg, h, sq_nonneg X, sq_nonneg V]
    have h₃ : X = 0 := (pow_eq_zero_iff two_ne_zero).mp h₁
    refine ⟨Real.sqrt (1 / 20), 0, Real.sqrt_nonneg _, le_rfl, ?_, ?_, ?_, ?_⟩
    · rw [Real.sq_sqrt (by norm_num)]; norm_num
    · rw [h₁, ← h, zero_mul]
    · rw [h₃, ← h, zero_mul, zero_mul]
    · rw [h₂, ← h, zero_mul]
  · have hs : 0 < Real.sqrt g := Real.sqrt_pos.mpr h
    have hq : Real.sqrt g ^ 2 = g := Real.sq_sqrt h.le
    refine ⟨X / Real.sqrt g, V / Real.sqrt g, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, hq, ← mul_div_assoc, ← mul_div_assoc, ← add_div, ← hg,
        div_self h.ne']
    · rw [div_pow, hq, mul_div_cancel₀ _ h.ne']
    · rw [div_mul_div_comm, ← pow_two, hq, mul_div_cancel₀ _ h.ne']
    · rw [div_pow, hq, mul_div_cancel₀ _ h.ne']

end HarmonicMap
