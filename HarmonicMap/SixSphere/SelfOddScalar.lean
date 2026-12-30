module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Numerical constants of the even angular matrix

III.3B.1, `main.tex` lines 12163–12193. Normalize the two squared
masses after lowering and bound the mixed entry by Cauchy–Schwarz.
-/

public section

namespace HarmonicMap

private theorem odd_scalar_cross {m a b c Z N : ℝ} (hm : 0 ≤ m)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha₂ : a ^ 2 = 3 / 2 * Z) (hb₂ : b ^ 2 = 3 * N)
    (hc : c ^ 2 ≤ 7 * m ^ 2 * (N * Z)) :
    72 * c ≤ 13 * (2 * 3.47 * m * a * b) := by
  have h : 0 ≤ m ^ 2 * (N * Z) := by linarith only [hc, sq_nonneg c]
  apply le_of_sq_le_sq _ (by positivity)
  simp only [mul_pow, ha₂, hb₂]
  linarith only [hc, h]

/-- The squared masses in the two coefficients of (3B.1). -/
theorem self_odd_scalar_data {m N Z d c U q : ℝ} (hm : 0 ≤ m) (hN : 0 ≤ N) (hZ : 0 ≤ Z)
    (hd : -(2.416 * m) * N ≤ d) (hc : c ^ 2 ≤ 7 * m ^ 2 * (N * Z))
    (hU : 2 / 231 * U = 3 * N + 3 / 2 * Z)
    (hq : 13 * (2 / 231 * q) =
      6 * (11.5 * ((N + 7 / 6 * Z) - (3 * N + 3 / 2 * Z) / 7) - 18 * (2 * (d - c / 3)))) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a ^ 2 = 231 / 2 * (3 / 2 * Z) ∧ b ^ 2 = 231 / 2 * (3 * N) ∧ U = a ^ 2 + b ^ 2 ∧
      q ≤ 3.372 * a ^ 2 + 2 * 3.47 * m * a * b + (1.012 + 13.41 * m) * b ^ 2 := by
  let a := Real.sqrt (3 / 2 * Z)
  let b := Real.sqrt (3 * N)
  let t := Real.sqrt (231 / 2)
  have ha : a ^ 2 = 3 / 2 * Z := Real.sq_sqrt (by positivity)
  have hb : b ^ 2 = 3 * N := Real.sq_sqrt (by positivity)
  have ht : t ^ 2 = 231 / 2 := Real.sq_sqrt (by norm_num)
  have hm' := odd_scalar_cross hm (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ha hb hc
  refine ⟨t * a, t * b, by unfold t a; positivity, by unfold t b; positivity,
    by rw [mul_pow, ht, ha], by rw [mul_pow, ht, hb], ?_, ?_⟩
  · rw [mul_pow, mul_pow, ht, ha, hb]
    linarith only [hU]
  · have he : 2 * 3.47 * m * (t * a) * (t * b) =
        231 / 2 * (2 * 3.47 * m * a * b) := by rw [← ht]; ring
    rw [he, mul_pow, mul_pow, ht, ha, hb]
    linarith only [hq, hm', hd, hN, hZ, mul_nonneg hm hN]

/-- The bound (3B.1) in angular degrees zero and two. -/
theorem self_odd_scalar {m N Z d c U q : ℝ} (hm : 0 ≤ m) (hN : 0 ≤ N) (hZ : 0 ≤ Z)
    (hd : -(2.416 * m) * N ≤ d) (hc : c ^ 2 ≤ 7 * m ^ 2 * (N * Z))
    (hU : 2 / 231 * U = 3 * N + 3 / 2 * Z)
    (hq : 13 * (2 / 231 * q) =
      6 * (11.5 * ((N + 7 / 6 * Z) - (3 * N + 3 / 2 * Z) / 7) - 18 * (2 * (d - c / 3)))) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ U = a ^ 2 + b ^ 2 ∧
      q ≤ 3.372 * a ^ 2 + 2 * 3.47 * m * a * b + (1.012 + 13.41 * m) * b ^ 2 := by
  obtain ⟨a, b, ha, hb, -, -, hu, he⟩ := self_odd_scalar_data hm hN hZ hd hc hU hq
  exact ⟨a, b, ha, hb, hu, he⟩

end HarmonicMap
