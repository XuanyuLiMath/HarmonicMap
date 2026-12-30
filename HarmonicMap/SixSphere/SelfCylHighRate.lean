module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Allocation of the higher round degrees by angular degree

III.4E.2–3 and III.4F.4, `main.tex` lines 15336–15350 and 15936–15948.
Compare the costs on each angular degree with the available round coefficient
in (RE11). The final mass collects angular degrees four and higher.
-/

public section

namespace HarmonicMap

/-- Every even round degree from four on covers the five angular contributions. -/
theorem self_cyl_high_even {a s L x₀ x₁ x₂ x₃ x₄ : ℝ}
    (ha : 0 ≤ a) (hs : 0 ≤ s) (hsa : s ≤ 0.60 * a) (hL : 36 ≤ L)
    (h₀ : 0 ≤ x₀) (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃) (h₄ : 0 ≤ x₄) :
    36 * s * x₀ + (8.88 * a + 32.35 * s) * x₁ + s * (L - 11.26) * x₂ +
      36 * s * x₃ + 34 * s * x₄ ≤ a * L * (x₀ + x₁ + x₂ + x₃ + x₄) := by
  have he := mul_le_mul_of_nonneg_left hL ha
  have h : 36 * s ≤ a * L := by linarith only [hsa, he, ha]
  have h1 : 8.88 * a + 32.35 * s ≤ a * L := by linarith only [hsa, he, ha]
  have h2 : s * (L - 11.26) ≤ a * L :=
    mul_le_mul (by linarith only [hsa, ha]) (by linarith) (by linarith only [hL]) ha
  have h4 : 34 * s ≤ a * L := by linarith only [h, hs]
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right h h₀) (mul_le_mul_of_nonneg_right h1 h₁))
    (mul_le_mul_of_nonneg_right h2 h₂)) (mul_le_mul_of_nonneg_right h h₃))
    (mul_le_mul_of_nonneg_right h4 h₄)

/-- The odd allocation applies both at degree five and on the higher odd tail. -/
theorem self_cyl_high_odd {t s L M x₁ x₂ x₃ x₄ : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hst : s ≤ 0.60 * t) (hL : 50 ≤ L)
    (hM : 34 ≤ M) (hML : 2 / 3 * L - 6 ≤ M)
    (h₁ : 0 ≤ x₁) (h₂ : 0 ≤ x₂) (h₃ : 0 ≤ x₃) (h₄ : 0 ≤ x₄) :
    (12 * t + 5.25 * s) * x₁ + s * (2 / 3 * L - 6) * x₂ + 14 * s * x₃ +
      34 * s * x₄ ≤ 0.671 * t * M * (x₁ + x₂ + x₃ + x₄) := by
  have he := mul_le_mul_of_nonneg_left hM ht
  have h1 : 12 * t + 5.25 * s ≤ 0.671 * t * M := by linarith only [he, ht, hst]
  have h2 : s * (2 / 3 * L - 6) ≤ 0.671 * t * M :=
    mul_le_mul (by linarith only [ht, hst]) hML (by linarith only [hL])
      (by linarith only [ht])
  have h4 : 34 * s ≤ 0.671 * t * M := by linarith only [he, ht, hst]
  have h3 : 14 * s ≤ 0.671 * t * M := by linarith only [hs, h4]
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right h1 h₁) (mul_le_mul_of_nonneg_right h2 h₂))
    (mul_le_mul_of_nonneg_right h3 h₃)) (mul_le_mul_of_nonneg_right h4 h₄)

/-- The coefficient of (RE11) satisfies both odd allocation thresholds from degree seven. -/
theorem self_cyl_high_coeff {L : ℝ} (hL : 84 ≤ L) :
    34 ≤ 2.33 * L - 47.78 ∧ 2 / 3 * L - 6 ≤ 2.33 * L - 47.78 := by
  constructor <;> linarith only [hL]

end HarmonicMap
