module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Off-diagonal entries of the strong multiplier

III.5A.2 of `main.tex`. Keep the two half-sums in the original units.
The determinant at the endpoint controls all smaller multipliers,
including the case of zero spread.
-/

public section

namespace HarmonicMap

private theorem ak_off_discriminant (K a : ℝ) :
    0 ≤ (1.215 * K - 1.052 * a) * (7.51 * K - 7.114 * a) -
      7.114 * (0.75 * K ^ 2 - 1.5 * a ^ 2) := by
  nlinarith only [sq_nonneg (a - (16.54403 / 36.309856) * K), sq_nonneg K]

/-- The determinant bound for an unnormalized pair of eigendirections in (AK1). -/
theorem self_ak_off_determinant {K a b : ℝ} (hK : 0 ≤ K) (hK' : K ≤ 7.114)
    (ha : 0 ≤ a) (hb : b ^ 2 ≤ 0.75 * K ^ 2 - 1.5 * a ^ 2) :
    0 ≤ 1.215 * K - 1.052 * a ∧ 0 < 7.51 - a ∧
      b ^ 2 ≤ (1.215 * K - 1.052 * a) * (7.51 - a) := by
  have hl : a ≤ K := by nlinarith only [hK, hb, sq_nonneg b]
  have h₁ : 0 ≤ 1.215 * K - 1.052 * a := by linarith only [hl, hK]
  refine ⟨h₁, by linarith only [hl, hK'], ?_⟩
  rcases hK.eq_or_lt with hz | hp
  · have h : a = 0 := le_antisymm (hl.trans_eq hz.symm) ha
    rw [← hz, h] at hb ⊢
    linarith only [hb]
  apply (mul_le_mul_iff_right₀ hp).mp
  have he := mul_nonneg (sub_nonneg.mpr hK')
    (add_nonneg (mul_nonneg h₁ ha) (sq_nonneg b))
  linarith only [he, ak_off_discriminant K a, hb]

/-- The two off-diagonal costs, allowing either sign in the mixed product. -/
theorem self_ak_off {K a b : ℝ} (hK : 0 ≤ K) (hK' : K ≤ 7.114)
    (ha : 0 ≤ a) (hb : b ^ 2 ≤ 0.75 * K ^ 2 - 1.5 * a ^ 2) (S N : ℝ) :
    1.052 * a * S ^ 2 + 2 * b * S * N + a * N ^ 2 ≤ 1.215 * K * S ^ 2 + 7.51 * N ^ 2 := by
  obtain ⟨-, hp, hd⟩ := self_ak_off_determinant hK hK' ha hb
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg S),
    sq_nonneg ((7.51 - a) * N - b * S)]

end HarmonicMap
