module

public import HarmonicMap.Defs.SelfAW
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# The two diagonal costs of the axial coefficient

III.4F.3 of `main.tex`. The two cleared quartics are positive
combinations of Bernstein polynomials.
-/

public section

namespace HarmonicMap

/-- The coefficients in front of the two factors of lx in (WH10). -/
theorem self_wh_ten_axial (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let s := 1 - x
    let u := s / (6 * (10 * s + 2))
    let v := s / (6 * (6 * s + 1))
    let A := selfAWU 0 x
    let B := selfAWU 6 x
    u * A ^ 2 + (5 * s / 72) * B ^ 2 ≤ 10.2 + (52.6 + 6.5 * x) * s ∧
    v * A ^ 2 + (s / 18) * B ^ 2 ≤ 17.45 + (42.1 + 5.2 * x) * s := by
  intro s u v A B
  have hs : 0 ≤ s := sub_nonneg.mpr hx'
  have h₁ : 0 < 6 * (10 * s + 2) := by positivity
  have h₂ : 0 < 6 * (6 * s + 1) := by positivity
  have hx₁ := sub_nonneg.mpr hx'
  constructor
  · unfold u
    rw [← le_sub_iff_add_le, div_mul_eq_mul_div, div_le_iff₀ h₁, ← sub_nonneg]
    have he : (10.2 + (52.6 + 6.5 * x) * s - (5 * s / 72) * B ^ 2) *
        (6 * (10 * s + 2)) - s * A ^ 2 =
        4 + (67422336 * (1 - x) ^ 4 +
          4155972128 * x * (1 - x) ^ 3 +
          14976549948 * x ^ 2 * (1 - x) ^ 2 +
          21329237481 * x ^ 3 * (1 - x) +
          9553459200 * x ^ 4) /
          80688000 := by
      unfold A B s selfAWU selfWRU
      ring
    rw [he]
    positivity
  · unfold v
    rw [← le_sub_iff_add_le, div_mul_eq_mul_div, div_le_iff₀ h₂, ← sub_nonneg]
    have he : (17.45 + (42.1 + 5.2 * x) * s - (s / 18) * B ^ 2) *
        (6 * (6 * s + 1)) - s * A ^ 2 =
        2 + (65369776 * (1 - x) ^ 4 +
          2480744920 * x * (1 - x) ^ 3 +
          13391012787 * x ^ 2 * (1 - x) ^ 2 +
          21866626518 * x ^ 3 * (1 - x) +
          10358322000 * x ^ 4) /
          100860000 := by
      unfold A B s selfAWU selfWRU
      ring
    rw [he]
    positivity

end HarmonicMap
