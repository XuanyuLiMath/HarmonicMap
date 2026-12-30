module

public import HarmonicMap.SixSphere.SelfAKPolynomial
public import HarmonicMap.SixSphere.SelfAKDiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The even diagonal potentials

III.5A.3 of `main.tex`. Round the coefficients of the two nonnegative radius powers
outwards before adding the remaining angular terms.
-/

public section

namespace HarmonicMap

/-- The costs of the two matrix deviations, including the reserve for the mixed integral. -/
theorem self_ak_even_coeff {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (p q : ℝ) :
    let s := r ^ 2
    let x := 1 - s
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let D := r * (39.6812 - 9.8865 * x)
    let V₀ := 30.15375 * r ^ 2 - 3.2385 * r ^ 4 - 0.14025 * r ^ 6
    let V := (-6) * lam - D + 0.75 * V₀
    let Vₙ := (-4) * lam - D + V₀
    let C := 26.67 + 37.27 * s + 2.72 * s * x - (29.795 + q) * r - 9.887 * r ^ 3
    let Cₙ := 38.98 + 43.33 * s + 3.58 * s * x -
      (29.795 + 8.24 * p + 0.684 * p ^ 2) * r - 9.887 * r ^ 3
    C + 6.70 - (50.2 + 13.5 * s) ≤ V - 0.0335 * V₀ - q * r ∧
      Cₙ - (50.2 + 13.5 * s) ≤ Vₙ - (8.24 * p + 0.684 * p ^ 2) * r := by
  intro s x k lam D V₀ V Vₙ C Cₙ
  have he : 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3 = V₀ := by
    unfold s V₀
    ring
  have h := self_ak_polynomial hr hr'
  dsimp only at h
  rw [he] at h
  have h₁ : 33.37 + 37.27 * s + 2.72 * s * x ≤ 50.2 + 13.5 * s + V - 0.0335 * V₀ + D := h.1
  have h₂ : 38.98 + 43.33 * s + 3.58 * s * x ≤ 50.2 + 13.5 * s + Vₙ + D := h.2
  have hD : D ≤ 29.795 * r + 9.887 * r ^ 3 := by
    unfold D x s
    linarith only [hr, pow_nonneg hr 3]
  constructor
  · unfold C
    linarith only [h₁, hD]
  · unfold Cₙ
    linarith only [h₂, hD]

end HarmonicMap
