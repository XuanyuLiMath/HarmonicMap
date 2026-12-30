module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity at one index

III.8.6 of `main.tex`: the bound for the inverse costs before (8.16), and the positivity that
follows from (8.17). The inverse costs appear through dual variables: `b² / (4 d)` is the largest
value of `b e - d e²`, and in the same way for the matrix.
-/

public section

namespace HarmonicMap

/-- A dual lower bound for the cost of one source. -/
theorem self_final_dual_one {b d : ℝ} (hd : 0 < d) (e : ℝ) :
    b * e - d * e ^ 2 ≤ b ^ 2 / (4 * d) := by
  rw [le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (b - 2 * d * e)]

/-- A dual lower bound for the cost of a pair of sources. -/
theorem self_final_dual_two {D M c : ℝ} (hD : 0 < D) (hd : 0 < M * D - c * c) (x y U V : ℝ) :
    x * U + y * V - (M * U ^ 2 - 2 * c * (U * V) + D * V ^ 2) ≤
      (D * (x * x) + c * (x * y + y * x) + M * (y * y)) / (4 * (M * D - c * c)) := by
  rw [le_div_iff₀ (by positivity)]
  have h₁ : 0 ≤ (D * (x - 2 * (M * U - c * V)) + c * (y - 2 * (D * V - c * U))) ^ 2 +
      (M * D - c * c) * (y - 2 * (D * V - c * U)) ^ 2 := by positivity
  have h₂ : D * ((D * (x * x) + c * (x * y + y * x) + M * (y * y)) -
      (x * U + y * V - (M * U ^ 2 - 2 * c * (U * V) + D * V ^ 2)) * (4 * (M * D - c * c))) =
      (D * (x - 2 * (M * U - c * V)) + c * (y - 2 * (D * V - c * U))) ^ 2 +
      (M * D - c * c) * (y - 2 * (D * V - c * U)) ^ 2 := by ring
  rw [← h₂] at h₁
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h₁ hD)

/-- A quadratic form with a positive discriminant margin is positive on the closed quadrant. -/
theorem self_final_quadrant {A B C x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxz : 20 * x ^ 2 + 280 * z ^ 2 = 1) (hB : 0 < B)
    (h : (C ≤ 0 ∧ 2 / 1000 ≤ A) ∨ C * C ≤ 4 * B * (A - 2 / 1000)) :
    0 < A * x ^ 2 + B * z ^ 2 - C * (x * z) := by
  have hn : 0 ≤ (A - 2 / 1000) * x ^ 2 + B * z ^ 2 - C * (x * z) := by
    rcases h with ⟨hC, hA⟩ | h
    · have h₁ := mul_nonneg (sub_nonneg.mpr hA) (sq_nonneg x)
      have h₂ := mul_nonneg (neg_nonneg.mpr hC) (mul_nonneg hx hz)
      have h₃ := mul_nonneg hB.le (sq_nonneg z)
      linarith only [h₁, h₂, h₃]
    · refine nonneg_of_mul_nonneg_right (a := 4 * B) ?_ (by positivity)
      linarith only [sq_nonneg (2 * B * z - C * x), mul_le_mul_of_nonneg_right h (sq_nonneg x)]
  rcases hx.eq_or_lt with h₀ | h₀
  · have hz₂ : z ^ 2 = 1 / 280 := by rw [← h₀] at hxz; linarith only [hxz]
    rw [← h₀, hz₂]
    linarith only [hB]
  · linarith only [hn, pow_pos h₀ 2]

/-- (8.16) and (8.17) at one index: the coefficients `a`, `b`, `c` of the column `b'`, multiplied by
the constraint, give a lower bound for the whole form at every choice of the dual variables. -/
theorem self_final_index {D M q A B C E x z U V e a₀ a₁ b₀ b₁ c₀ c₁ : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hxz : 20 * x ^ 2 + 280 * z ^ 2 = 1) (hD : 0 < D) (hd : 0 < M * D - q * q) (he : e ≤ E) :
    let Q := fun x₀ x₁ y₀ y₁ : ℝ =>
      (D * (x₀ * y₀) + q * (x₀ * y₁ + x₁ * y₀) + M * (x₁ * y₁)) / (4 * (M * D - q * q))
    let A' := A - 20 * E - Q a₀ a₁ a₀ a₁ / 20
    let B' := B - 280 * E - Q b₀ b₁ b₀ b₁ / 20 - Q c₀ c₁ c₀ c₁ / 280
    let C' := C + Q a₀ a₁ b₀ b₁ / 10
    0 < B' → ((C' ≤ 0 ∧ 2 / 1000 ≤ A') ∨ C' * C' ≤ 4 * B' * (A' - 2 / 1000)) →
    0 < A * x ^ 2 + B * z ^ 2 - C * (x * z) - e -
      ((a₀ * x ^ 2 + b₀ * (x * z) + c₀ * z ^ 2) * U + (a₁ * x ^ 2 + b₁ * (x * z) + c₁ * z ^ 2) * V -
        (M * U ^ 2 - 2 * q * (U * V) + D * V ^ 2)) := by
  intro Q A' B' C' hB h
  have h₁ := self_final_quadrant hx hz hxz hB h
  have h₂ := self_final_dual_two hD hd (a₀ * x + b₀ * z) (a₁ * x + b₁ * z) (20 * x * U) (20 * x * V)
  have h₃ := self_final_dual_two hD hd (c₀ * z) (c₁ * z) (280 * z * U) (280 * z * V)
  have e₁ : (D * ((a₀ * x + b₀ * z) * (a₀ * x + b₀ * z)) + q * ((a₀ * x + b₀ * z) *
      (a₁ * x + b₁ * z) + (a₁ * x + b₁ * z) * (a₀ * x + b₀ * z)) + M * ((a₁ * x + b₁ * z) *
      (a₁ * x + b₁ * z))) / (4 * (M * D - q * q)) =
      Q a₀ a₁ a₀ a₁ * x ^ 2 + 2 * Q a₀ a₁ b₀ b₁ * (x * z) + Q b₀ b₁ b₀ b₁ * z ^ 2 := by
    unfold Q; ring
  have e₂ : (D * (c₀ * z * (c₀ * z)) + q * (c₀ * z * (c₁ * z) + c₁ * z * (c₀ * z)) +
      M * (c₁ * z * (c₁ * z))) / (4 * (M * D - q * q)) = Q c₀ c₁ c₀ c₁ * z ^ 2 := by
    unfold Q; ring
  rw [e₁] at h₂
  rw [e₂] at h₃
  have hW : (M * U ^ 2 - 2 * q * (U * V) + D * V ^ 2) * (20 * x ^ 2 + 280 * z ^ 2) =
      M * U ^ 2 - 2 * q * (U * V) + D * V ^ 2 := by rw [hxz, mul_one]
  have hE : E * (20 * x ^ 2 + 280 * z ^ 2) = E := by rw [hxz, mul_one]
  have h₄ : 0 < A * x ^ 2 + B * z ^ 2 - C * (x * z) - E * (20 * x ^ 2 + 280 * z ^ 2) -
      (Q a₀ a₁ a₀ a₁ * x ^ 2 + 2 * Q a₀ a₁ b₀ b₁ * (x * z) + Q b₀ b₁ b₀ b₁ * z ^ 2) / 20 -
      Q c₀ c₁ c₀ c₁ * z ^ 2 / 280 := by
    refine h₁.trans_eq ?_
    unfold A' B' C'
    ring
  rw [← hW]
  linarith only [h₂, h₃, h₄, hE, he]

end HarmonicMap
