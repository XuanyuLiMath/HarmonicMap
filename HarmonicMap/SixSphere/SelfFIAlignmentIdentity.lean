module

public import HarmonicMap.SixSphere.SelfFITraceIdentity
import Mathlib.Tactic.Ring

/-!
# Alignment of the diagonal forcing with the centered strong axes

III.3D.1, `main.tex` lines 12977–12994. The constant contribution
vanishes on subtracting the mean, leaving three quadratic errors.
-/

open Finset

public section

namespace HarmonicMap

/-- Translation to the error coordinates of (FI3), before removing the trace. -/
theorem self_fi_alignment_identity {a A t δ n T m₀ m₂ c c' L k r : ℝ}
    (ht : t = a - A) (hd : δ = 2 * A * t + t ^ 2 - n / 6)
    (hL : L = (12 + m₂) * A) (hk : k * c' = c * (2 * A * L - m₀)) :
    c * r * (m₀ * a - 12 * A * δ - m₂ * (a * δ) - 2.660625 * (a * δ ^ 2) + 2 * T) +
        k * (c' * r * t) =
      -(c * r) * (L * (t ^ 2 - n / 6) + m₂ * (t * δ) + 2.660625 * (a * δ ^ 2)) +
        c * r * (m₀ * A + 2 * T) := by
  rw [show k * (c' * r * t) = k * c' * r * t by ring, hk, hd, ht, hL]
  ring

/-- A trace-free shift commutes with centering the diagonal coefficients. -/
theorem self_fi_alignment_center (C t : Fin 6 → ℝ) (k c : ℝ) (ht : ∑ i, t i = 0) :
    let F := fun i => C i + k * (c * t i)
    ∀ i, F i - (∑ j, F j) / 6 = C i - (∑ j, C j) / 6 + k * (c * t i) := by
  intro F i
  simp only [F, sum_add_distrib, ← mul_sum, ht, mul_zero, add_zero]
  ring

end HarmonicMap
