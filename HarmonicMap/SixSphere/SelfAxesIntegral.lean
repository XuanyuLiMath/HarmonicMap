module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Radial averaging for the spread constraint

III.2B.3, `main.tex` lines 11154–11178. Keep the multiplier free
and factor the two angular pairings through the radial integral.
-/

open MeasureTheory Filter

public section

namespace HarmonicMap

/-- Radial integration of a zero whose first term has a prescribed mean. -/
theorem self_axes_integral {ν : Measure ℝ} {U Y Z : ℝ → ℝ} {M : ℝ} (k c : ℝ)
    (iu : Integrable U ν) (iy : Integrable Y ν) (iz : Integrable Z ν)
    (hu : (∫ t, U t ∂ν) = M)
    (hz : ∀ᵐ t ∂ν, U t + c * Y t + Z t = 0) :
    k * M + c * k * (∫ t, Y t ∂ν) + k * (∫ t, Z t ∂ν) = 0 := by
  have h : (∫ t, U t + c * Y t + Z t ∂ν) = 0 := by
    rw [integral_congr_ae (show (fun t => U t + c * Y t + Z t) =ᵐ[ν] fun _ => 0 from hz),
      integral_zero]
  have i : Integrable (fun t => U t + c * Y t) ν := iu.add (iy.const_mul _)
  rw [integral_add i iz, integral_add iu (iy.const_mul _), integral_const_mul, hu] at h
  linear_combination k * h

end HarmonicMap
