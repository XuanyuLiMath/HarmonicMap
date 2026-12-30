module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The three round contributions in the strong comparison

III.5B–D and III.6A.1 of `main.tex`. Combine the estimates before reserving
the linear part of (RE12) for the matrix comparison. The parameter t
is the full odd multiplier a / (1 - m).
-/

public section

namespace HarmonicMap

/-- Keep the cubic charge, the first mode from degree five and both higher angular series. -/
theorem self_hr_pack {a t U V W C D H E F G A B L : ℝ} (ht : 0 ≤ t)
    (he : U + a * (36 * C + E) ≤ A) (ho : V + a * F ≤ a * B)
    (hr : W + 0.60 * G ≤ D + 0.60 * L)
    (hh : H ≤ a * E + a * F + 0.60 * t * G) :
    U + V + 36 * a * C + t * W + H ≤ A + a * B + t * (D + 0.60 * L) := by
  linarith only [he, ho, mul_le_mul_of_nonneg_left hr ht, hh]

end HarmonicMap
