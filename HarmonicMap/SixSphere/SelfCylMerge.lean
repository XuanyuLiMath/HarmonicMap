module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Combining the two weak allocations

III.2A.1 and III.4E.3 of `main.tex`. The two parity tails together give
the full angular tail. The first modes and both radial sources
remain separate.
-/

public section

namespace HarmonicMap

/-- The four weak charges and the two scalar radial terms from (RE11). -/
theorem self_cyl_merge {a t s X Y u v D F E G A B H K J M N Q : ℝ}
    (he : D + 8.88 * a * X + 32.35 * s * (X - u) + s * E + 36 * s * A + 34 * s * H ≤
      8.88 * a * u + 1.644 * t * Q + a * M)
    (ho : F + (12 * t * Y + 5.25 * s * (Y - v) + s * G + 14 * s * B + 34 * s * K) ≤ t * N)
    (hj : H + K = J) :
    D + F + (8.88 * a * X + 32.35 * s * (X - u)) +
      (12 * t * Y + 5.25 * s * (Y - v)) +
      (s * (E + G) + 36 * s * A + 14 * s * B + 34 * s * J) ≤
      a * M + 8.88 * a * u + 1.644 * t * Q + t * N := by
  rw [← hj]
  linarith only [he, ho]

end HarmonicMap
