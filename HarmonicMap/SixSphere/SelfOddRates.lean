module

public import HarmonicMap.Defs.Harmonics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Adjacent skew costs from the raising estimate

III.3B.1–2, `main.tex` lines 12192–12227. Apply the coefficient in (SN1)
directly, keeping the sharper values at degrees five and seven.
-/

public section

namespace HarmonicMap

/-- Uniform and low-degree bounds on the squared skew coefficient. -/
theorem self_odd_rates (j : ℕ) :
    let k := (j : ℝ) + 2
    let G := 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
    let h := 16 * (2 * (j : ℝ) + 7) / 9
    G * (h ^ 2 * (2 / 3)) ≤ (4.08 * (2 * (j : ℝ) + 7)) ^ 2 ∧
    (j = 7 → G * (h ^ 2 * (2 / 3)) ≤ 69 ^ 2) ∧
    (j = 5 → G * (h ^ 2 * (2 / 3)) ≤ 32.1 * 78) ∧
    (j = 5 → G * (h ^ 2 * (2 / 3)) ≤ 31.1 * 80.5) := by
  intro k G h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hG : G ≤ 63 / 8 := by
      dsimp only [G, k]
      rw [div_le_iff₀ (by positivity)]
      linarith only [Nat.cast_nonneg (α := ℝ) j]
    have hw := mul_le_mul_of_nonneg_right hG (show 0 ≤ h ^ 2 * (2 / 3) by positivity)
    apply hw.trans
    unfold h
    linarith only [sq_nonneg (2 * (j : ℝ) + 7)]
  all_goals
    intro hj
    subst j
    norm_num [G, k, h]

/-- On the far tail, each diagonal covers the costs for both its neighbours. -/
theorem self_odd_price (j : ℕ) (hj : 9 ≤ j) :
    4.08 * (4 * (j : ℝ) + 10) ≤ 2.33 * sphericalEigenvalue 6 j - 47.78 := by
  have h : (9 : ℝ) ≤ j := by exact_mod_cast hj
  unfold sphericalEigenvalue
  push_cast
  linarith only [h, sq_nonneg ((j : ℝ) - 9)]

end HarmonicMap
