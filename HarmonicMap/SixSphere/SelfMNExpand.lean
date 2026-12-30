module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The three polynomial lower bounds in (FR6)

III.7C.4 of `main.tex`. After expansion the cubic term absorbs the
higher powers in the first bound. The quadratic terms suffice in
the other two bounds since powers of p decrease on the unit interval.
-/

public section

namespace HarmonicMap

/-- Lower bounds for the constant, linear and quadratic coefficients in g
after substituting the upper bound for the symmetric parameter b. -/
theorem self_mn_expand {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let y := p ^ 2
    let b := 0.605 * p + 0.395 * y
    let h := 1 + 0.28 * p + 0.04 * y
    let δ := 0.05 + 0.19 * y
    4.352 - 4.282 * p - 0.587 * y ≤
      3.998 - 7.24 * b + (0.922 - 0.369 * b) * y + 7.12 * h * δ - 0.70 * h ^ 2 * δ ^ 2 ∧
    -3.714 + 3.523 * p + 1.10 * y ≤
      -3.644 + 2.594 * b + 0.271 * y + 7.12 * (h - 1) - 1.4 * h ^ 2 * δ ∧
    1.122 - 0.725 * p - 0.345 * y ≤ 1.822 - 0.55 * b - 0.70 * h ^ 2 := by
  dsimp only
  have step (i : ℕ) : p ^ i * p ≤ p ^ i :=
    mul_le_of_le_one_right (pow_nonneg hp i) hp'
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hp, sq_nonneg p, pow_nonneg hp 3, step 3, step 4, step 5, step 6, step 7]
  · linarith only [hp, sq_nonneg p, step 2, step 3, step 4, step 5]
  · linarith only [hp, sq_nonneg p, step 2, step 3]

end HarmonicMap
