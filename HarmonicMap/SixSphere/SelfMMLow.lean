module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Endpoint bounds for the first two lines in (FI6)

III.7C.4 of `main.tex`. Increase both potential
weights to their rational upper bounds before interpolation.
-/

public section

namespace HarmonicMap

/-- A common interpolated floor for the two affine symmetric terms. -/
theorem self_mm_low {b g ν ξ ζ x z : ℝ} (hg : 0 ≤ g) (hν : 0 ≤ ν)
    (hx : 0 ≤ x) (hxz : x ≤ z) (hξ : ξ ≤ x) (hζ : ζ ≤ z)
    (hn : 1.5 * x ≤ ν) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let J := 10.81 - 1032 * ν - 1007 * x - 782 * z
    let K := 1.05 - 702 * ν - 778 * x - 481 * z - 0.48 * g
    (1 - b) * J + b * K ≤ min (15.25 - 14.2 * b - 702 * ν - 778 * ξ - 481 * ζ)
      (11.94 - 0.71 * (14.2 * b) - 339 * ν - 1104 * ξ - 408 * ζ) := by
  intro J K
  have h₁ : J ≤ 15.25 - 702 * ν - 778 * ξ - 481 * ζ := by
    unfold J
    linarith only [hν, hx, hxz, hξ, hζ]
  have h₂ : K ≤ 15.25 - 14.2 - 702 * ν - 778 * ξ - 481 * ζ := by
    unfold K
    linarith only [hg, hξ, hζ]
  have h₃ : J ≤ 11.94 - 339 * ν - 1104 * ξ - 408 * ζ := by
    unfold J
    linarith only [hν, hx, hxz, hξ, hζ]
  have h₄ : K ≤ 11.94 - 0.71 * 14.2 - 339 * ν - 1104 * ξ - 408 * ζ := by
    unfold K
    linarith only [hg, hx, hxz, hξ, hζ, hn]
  have hv := sub_nonneg.mpr hb'
  refine le_min ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left h₁ hv, mul_le_mul_of_nonneg_left h₂ hb]
  · linarith only [mul_le_mul_of_nonneg_left h₃ hv, mul_le_mul_of_nonneg_left h₄ hb]

end HarmonicMap
