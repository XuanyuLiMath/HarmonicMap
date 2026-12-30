module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Completing the two weak squares in (XO)

III.4D.2, `main.tex` lines 14947–14959. Bound the two costs using
the adjusted ratio t and complete each square against its own
positive diagonal coefficient.
-/

public section

namespace HarmonicMap

/-- The two factors for the odd and even weak remainders. -/
theorem self_xo_prices {ρ R t : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) (hr : R = ρ * t) :
    0 < 7.324 - 2.17 * R ∧
      107.8 * (1 - t) ≤ 7.94 * (13.6 * (1 - t)) ∧
      107.8 * (1 - t) ≤ (14.8 * ((1 - t) / (1 - 0.30 * t))) * (7.324 - 2.17 * R) := by
  have hR : R < ρ := by
    rw [hr]
    exact mul_lt_of_lt_one_right hρ ht'
  have hRt : R ≤ t := by
    rw [hr]
    exact mul_le_of_le_one_left ht hρ'
  refine ⟨by linarith only [hR, hρ'], by linarith only [ht'], ?_⟩
  have hd : 0 < 1 - 0.30 * t := by linarith only [ht']
  have h : 107.8 * (1 - 0.30 * t) ≤ 14.8 * (7.324 - 2.17 * R) := by
    linarith only [hRt, ht]
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (le_div_iff₀ hd).mpr
  linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ht'.le)]

/-- A bound on the squared coupling suffices to absorb the mixed term. -/
theorem self_xo_complete {a d χ q : ℝ} (hd : 0 < d) (h : a ^ 2 ≤ 4 * d * (χ * q))
    (x u : ℝ) : a * x * u ≤ d * x ^ 2 + χ * q * u ^ 2 := by
  apply le_of_mul_le_mul_left _ hd
  linarith only [sq_nonneg (2 * d * x - a * u), mul_le_mul_of_nonneg_right h (sq_nonneg u)]

end HarmonicMap
