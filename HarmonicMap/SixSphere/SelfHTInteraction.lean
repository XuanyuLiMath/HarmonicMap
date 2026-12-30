module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# Interaction cost on the higher angular modes

III.5B.2 of `main.tex`. Both angular ranges give the same linear
majorant for the interaction. Complete the square and retain the
remaining fraction of the angular derivative.
-/

public section

namespace HarmonicMap

/-- The two rounded coefficients obtained from the squared angular bounds. -/
theorem self_ht_interaction_rates :
    2 * 2.82 * Real.sqrt (4 / 3) ≤ 6.514 ∧
    2 * 2.82 * Real.sqrt 1.4 ≤ 6.674 := by
  constructor <;> apply le_of_sq_le_sq _ (by norm_num) <;>
    rw [mul_pow, Real.sq_sqrt (by norm_num)] <;> norm_num

private theorem ht_interaction_linear {n c : ℝ} (hn : 0 ≤ n)
    (hd : (32 ≤ n ^ 2 ∧ c ≤ 6.514) ∨ (34 ≤ n ^ 2 ∧ c ≤ 6.674)) :
    43.5 + c * n ≤ 14.21 * n := by
  rcases hd with ⟨hx, hc⟩ | ⟨hx, hc⟩
  · have h : 43.5 ≤ 7.696 * n := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hx]
    linarith only [h, mul_le_mul_of_nonneg_right hc hn]
  · have h : 43.5 ≤ 7.536 * n := by
      apply le_of_sq_le_sq _ (by positivity)
      linarith only [hx]
    linarith only [h, mul_le_mul_of_nonneg_right hc hn]

/-- The interaction costs at most 72.4s after reserving 7.68σ/s. -/
theorem self_ht_interaction {n c s σ : ℝ} (hn : 0 ≤ n) (hc : 0 ≤ c)
    (hs : 0 < s) (hs' : s ≤ 1) (hσ : 0 ≤ σ)
    (hd : (32 ≤ n ^ 2 ∧ c ≤ 6.514) ∨ (34 ≤ n ^ 2 ∧ c ≤ 6.674)) :
    (43.5 + c * n) ^ 2 < 4 * (0.76 * n ^ 2 - 2) * 72.4 ∧
    (43.5 + c * n) * Real.sqrt σ + 2 * σ + 7.68 * σ / s ≤
      σ * n ^ 2 / s + 72.4 * s := by
  have hx : 32 ≤ n ^ 2 := hd.elim (fun h => h.1) (fun h => by linarith only [h.1])
  have hq : (43.5 + c * n) ^ 2 < 4 * (0.76 * n ^ 2 - 2) * 72.4 := by
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (ht_interaction_linear hn hd) 2) ?_
    linarith only [hx]
  refine ⟨hq, ?_⟩
  have he := sq_nonneg ((43.5 + c * n) * Real.sqrt σ - 2 * 72.4 * s)
  rw [sub_sq, mul_pow, Real.sq_sqrt hσ] at he
  field_simp
  linarith only [he, mul_le_mul_of_nonneg_right hq.le hσ,
    mul_le_mul_of_nonneg_right hx hσ, mul_le_mul_of_nonneg_right hs' hσ]

end HarmonicMap
