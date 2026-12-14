module

public import HarmonicMap.Defs.Link
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import HarmonicMap.Port.RadialHardySharp

/-!
# Sharpness of the radial Hardy constant

For every `d` and every `c > h = (d - 1)² / 4` there is a smooth, compactly supported profile `η`
vanishing near `0` whose radial Hardy quotient `∫ r^d η'² / ∫ r^{d-2} η²` is below `c`
(`main.tex` `pr:link`, lines 267–271). The weight `r^{d-2}` is written `r ^ d * (r ^ 2)⁻¹` so that
the statement makes sense for every natural `d`.
-/

open MeasureTheory
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- Sharpness of the radial Hardy constant in the low dimensions `d ∈ {0, 1}`, where the mass
weight `r^{d-2}` is a negative power (log substitution `r = eᵗ`, `main.tex` line 267). -/
theorem exists_radialHardy_sharp_of_lt_two (d : ℕ) (hd : d < 2) {c : ℝ} (hc : hShift d < c) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) ∧
      0 < (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2) ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv η r ^ 2) <
        c * ∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2 := by
  sorry

/-- Sharpness of the radial Hardy constant `hShift d = (d - 1)² / 4`, for every `d`. -/
theorem exists_radialHardy_sharp (d : ℕ) {c : ℝ} (hc : hShift d < c) :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) ∧
      0 < (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2) ∧
      (∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv η r ^ 2) <
        c * ∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2 := by
  sorry

end HarmonicMap
