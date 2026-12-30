module

public import HarmonicMap.Defs.SelfFO
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Affine dependence of the odd quadratic form

III.5D.4 of `main.tex`. Interpolate the original rows in p² and g.
The descending pivots themselves need no interpolation.
-/

public section

namespace HarmonicMap

private theorem plus {U V : ℝ → ℝ → ℝ → ℝ}
    (hu : ∃ c k m q : ℝ, 0 ≤ q ∧ 13.12 * q ≤ m ∧
      ∀ x g d, U x g d = c + k * x + m * g - d * q)
    (hv : ∃ c k m q : ℝ, 0 ≤ q ∧ 13.12 * q ≤ m ∧
      ∀ x g d, V x g d = c + k * x + m * g - d * q) :
    ∃ c k m q : ℝ, 0 ≤ q ∧ 13.12 * q ≤ m ∧
      ∀ x g d, U x g d + V x g d = c + k * x + m * g - d * q := by
  obtain ⟨c, k, m, q, hq, hm, he⟩ := hu
  obtain ⟨a, b, r, s, hs, hr, hf⟩ := hv
  refine ⟨c + a, k + b, m + r, q + s, add_nonneg hq hs,
    by rw [mul_add]; exact add_le_add hm hr, ?_⟩
  intro x g d
  rw [he, hf]
  ring

private theorem row (F : ℕ → ℝ) (j : ℕ) (hj : 13.5 ≤ selfFOWeight j) :
    ∃ c k m q : ℝ, 0 ≤ q ∧ 13.12 * q ≤ m ∧
      ∀ x g d, selfFORow x g d F j = c + k * x + m * g - d * q := by
  let h := selfZonalH F j ^ 2
  let q := F j ^ 2
  let w := selfFOWeight j
  refine ⟨selfFORow 0 0 0 F j, -5.76 * h + 0.075 * w * q,
    (w - if j = 3 then 0.38 else 0) * q, q, sq_nonneg _, ?_, ?_⟩
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold w
    split <;> linarith only [hj]
  · intro x g d
    unfold h w q selfFORow selfFOA selfFOC
    split <;> ring

/-- The slope in g covers the continuation of H beyond the final knot. -/
theorem self_fo_affine (F : ℕ → ℝ) :
    ∃ c k m q : ℝ, 0 ≤ q ∧ 13.12 * q ≤ m ∧
      ∀ x g d, selfFOForm x g d F = c + k * x + m * g - d * q := by
  have r₃ := row F 3 (by norm_num [selfFOWeight])
  have r₅ := row F 5 (by norm_num [selfFOWeight])
  have r₇ := row F 7 (by norm_num [selfFOWeight])
  have r₉ := row F 9 (by norm_num [selfFOWeight])
  have r₁ := row F 11 (by norm_num [selfFOWeight])
  exact plus (plus (plus (plus r₃ r₅) r₇) r₉) r₁

end HarmonicMap
