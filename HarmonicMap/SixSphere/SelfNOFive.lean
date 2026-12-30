module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The fifth coefficient in (7B.7)

III.7B.6 of `main.tex`. The fifth row of (FI14) bounds the mixed
term by 18.6 XV. Complete a square for each endpoint.
-/

public section

namespace HarmonicMap

/-- The signed fifth projection lies between the two multiples of the strong mass. -/
theorem self_no_five {p X V Y a b E : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hy : |Y| ≤ X * V)
    (ha : a ∈ Set.Icc (-7.3) (-2.3)) (hb : b ∈ Set.Icc (-15.3) (-9.7))
    (he : |E| ≤ p * (1.1 * X ^ 2 + 3.3 * X * V) + (2.8 + 1.9 * p) * V ^ 2) :
    let g := 20 * X ^ 2 + 280 * V ^ 2
    a * X ^ 2 + b * Y + E ∈ Set.Icc (-0.5 * g) (0.11 * g) := by
  have hb' : |b| ≤ 15.3 := abs_le.mpr ⟨hb.1, by linarith only [hb.2]⟩
  have hY : |b * Y| ≤ 15.3 * (X * V) := by
    rw [abs_mul]
    exact mul_le_mul hb' hy (abs_nonneg _) (by norm_num)
  have hE : |E| ≤ 1.1 * X ^ 2 + 3.3 * X * V + 4.7 * V ^ 2 := by
    have h₁ : 0 ≤ 1.1 * X ^ 2 + 3.3 * X * V := by
      linarith only [sq_nonneg X, mul_nonneg hx hv]
    have h₂ : 2.8 + 1.9 * p ≤ (4.7 : ℝ) := by
      linarith only [mul_le_mul (le_refl (1.9 : ℝ)) hp' hp (by norm_num)]
    linarith only [he, mul_le_mul_of_nonneg_right hp' h₁,
      mul_le_mul_of_nonneg_right h₂ (sq_nonneg V)]
  dsimp only
  constructor
  · linarith only [mul_le_mul_of_nonneg_right ha.1 (sq_nonneg X),
      (abs_le.mp hY).1, (abs_le.mp hE).1, sq_nonneg (1.6 * X - 9.3 * V), sq_nonneg V]
  · linarith only [mul_le_mul_of_nonneg_right ha.2 (sq_nonneg X),
      (abs_le.mp hY).2, (abs_le.mp hE).2, sq_nonneg (3.4 * X - 9.3 * V), sq_nonneg V]

end HarmonicMap
