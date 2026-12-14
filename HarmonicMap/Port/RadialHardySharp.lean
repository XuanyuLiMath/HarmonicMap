/-
To be ported (statement copied verbatim, namespace changed from `TauCeti` to `HarmonicMap`) from
TauCetiProject/TauCeti, commit 0cbc0c7478bfe63a61e0380dde483d6e9017c1c2,
file TauCeti/Analysis/Calculus/Hardy/Radial/Sharp.lean, theorem
`exists_smooth_radialHardy_weighted_lt` (line 126). Authors: The Tau Ceti contributors.
License: Apache-2.0. Port unit: that theorem, its private `radialLogProfile` helpers,
`radialHardy_weighted_remainder` (Hardy/Radial/Basic.lean) and `integral_deriv_sq_comp_div`
(TauCeti/MeasureTheory/Integral/Dilation.lean). TauCeti pins a newer Mathlib; the proof needs
adaptation to our pin (Lean v4.36.0, Mathlib fc4f59e5).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Sharpness of the weighted radial Hardy inequality (port)

For `m : ℕ` and `c > ((m + 1) / 2)²` there is a smooth compactly supported profile vanishing near
`0` with `∫ r^(m+2) f'² < c ∫ r^m f²` (log substitution `r = eˣ`, dilated bump).
-/

open MeasureTheory Set
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- Sharpness of the weighted radial Hardy constant `((m + 1) / 2)²` (TauCeti). -/
theorem exists_smooth_radialHardy_weighted_lt {m : ℕ} {c : ℝ} (hc : ((m + 1 : ℝ) / 2) ^ 2 < c) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∃ ε > 0, EqOn f 0 (Iio ε)) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (m + 2) * deriv f r ^ 2) <
        c * ∫ r in Ioi (0 : ℝ), r ^ m * f r ^ 2 := by
  sorry

end HarmonicMap
