module

public import HarmonicMap.Defs.Harmonics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Adjacent skew costs on the even tail

III.3C.1, `main.tex` lines 12429–12469. The coefficient of (SN1) pays
for the two low pairings in (RE8). From degree ten onwards the diagonal
covers the charges of both neighbours.
-/

public section

namespace HarmonicMap

/-- Bounds for the squared skew coefficients on the pairs starting at six and eight. -/
theorem self_even_rates (j : ℕ) :
    let k := (j : ℝ) + 2
    let G := 63 * k * (k - 1) / (2 * (2 * k + 3) * (2 * k + 5))
    let h := 16 * (2 * (j : ℝ) + 7) / 9
    (j = 6 → G * (h ^ 2 * (2 / 3)) ≤ 63.3 ^ 2) ∧
    (j = 8 → G * (h ^ 2 * (2 / 3)) ≤ 77 ^ 2) := by
  intro k G h
  constructor <;> intro hj <;> subst j <;> norm_num [G, k, h]

/-- The two adjacent skew charges are covered by the even tail diagonal. -/
theorem self_even_price (j : ℕ) (hj : 10 ≤ j) {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243) :
    4.08 * (4 * (j : ℝ) + 10) * m ≤ (1.406 + m) * sphericalEigenvalue 6 j - 78.56 := by
  have h : (10 : ℝ) ≤ j := by exact_mod_cast hj
  have he : 0 ≤ m * sphericalEigenvalue 6 j := by
    unfold sphericalEigenvalue
    push_cast
    exact mul_nonneg hm (mul_nonneg (Nat.cast_nonneg _) (by linarith only [h]))
  apply (mul_le_mul_of_nonneg_left hm' (show 0 ≤ 4.08 * (4 * (j : ℝ) + 10) by positivity)).trans
  unfold sphericalEigenvalue at he ⊢
  push_cast at he ⊢
  linarith only [h, he, sq_nonneg ((j : ℝ) - 10)]

end HarmonicMap
