module

public import HarmonicMap.Defs.SelfLG
public import HarmonicMap.Defs.SelfLY
import Mathlib.Tactic.Linarith

/-!
# The three secants in (FI6)

III.7C.1 of `main.tex`. Keep the two angular columns
together. Their combined chord gap is nonnegative when ζ ≥ ξ.
-/

public section

namespace HarmonicMap

/-- The subtracted polynomial lies below the chord between the two endpoint budgets. -/
theorem self_mi_chord {x ν ξ ζ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 0.58)
    (hν : 0 ≤ ν) (hξ : 0 ≤ ξ) (hζ : ξ ≤ ζ) :
    let t := 50 * x / 29
    3 * ν * selfLGSym x + 2 * ξ * selfLYLower x + ζ * selfLYUpper x ≤
      (1 - t) * (702 * ν + 778 * ξ + 481 * ζ) +
        t * (339 * ν + 1104 * ξ + 408 * ζ) := by
  intro t
  have hb := mul_nonneg hx (sub_nonneg.mpr hx')
  have hc := mul_nonneg hb (sub_nonneg.mpr hx')
  have hp : 3 * selfLGSym x ≤ (1 - t) * 702 + t * 339 := by
    unfold selfLGSym t
    linarith only [hc, hb, hx]
  have hs : selfLYUpper x ≤ (1 - t) * 481 + t * 408 := by
    unfold selfLYUpper t
    linarith only [hc, hb, hx]
  have hq : 2 * selfLYLower x + selfLYUpper x ≤
      (1 - t) * (778 + 481) + t * (1104 + 408) := by
    unfold selfLYLower selfLYUpper t
    linarith only [hc, hb, hx]
  linarith only [mul_le_mul_of_nonneg_left hp hν, mul_le_mul_of_nonneg_left hq hξ,
    mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hζ)]

end HarmonicMap
