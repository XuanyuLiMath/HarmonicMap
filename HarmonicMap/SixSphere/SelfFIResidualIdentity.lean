module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Residual identity for the trace-free cubic coefficient

III.3D.1, `main.tex` lines 12946–12962. The two expressions for the
amplitude deviation separate the linear term in δ from the centered
square and the smaller residual. The remaining scalar is common to
all six axes.
-/

public section

namespace HarmonicMap

/-- The pointwise expansion before subtracting the six-axis mean in (FI3). -/
theorem self_fi_residual_identity {a A t δ n v T m₀ m₂ : ℝ}
    (ha : 0.75 ≤ a) (hA : 1.0625 ≤ A) (ht : t = a - A)
    (hd : δ = 2 * A * t + t ^ 2 - n / 6) :
    let J := (12 + m₂) * A - m₀ / (2 * A)
    let q := m₂ / (a + A) + 2.660625 * a - 3.86
    let R := m₀ / (2 * A) * (t ^ 2 - n / 6) + (m₂ * n / (6 * (a + A))) * δ
    let D := 3.86 * (δ ^ 2 - 7 * v / 6) + (q * δ ^ 2 + R)
    m₀ * a - 12 * A * δ - m₂ * (a * δ) - 2.660625 * (a * δ ^ 2) + 2 * T =
      -(J * δ + D) + (m₀ * A + 2 * T - 3.86 * (7 * v / 6)) := by
  intro J q R D
  have h₁ : δ - (t ^ 2 - n / 6) = 2 * A * (a - A) := by rw [hd, ht]; ring
  have h₂ : δ + n / 6 = (a + A) * (a - A) := by rw [hd, ht]; ring
  have he₁ : m₀ / (2 * A) * (δ - (t ^ 2 - n / 6)) = m₀ * (a - A) := by
    rw [h₁, ← mul_assoc, div_mul_cancel₀ _ (by linarith only [hA])]
  have he₂ : m₂ / (a + A) * (δ + n / 6) * δ = m₂ * (a - A) * δ := by
    rw [h₂, ← mul_assoc, div_mul_cancel₀ _ (by linarith only [ha, hA])]
  unfold J D q R
  rw [mul_comm 6 (a + A), ← div_mul_div_comm]
  linarith only [he₁, he₂]

end HarmonicMap
