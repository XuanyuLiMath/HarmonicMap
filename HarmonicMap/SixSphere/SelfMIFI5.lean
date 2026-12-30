module

public import HarmonicMap.Defs.SelfMI
public import HarmonicMap.SixSphere.SelfMISkew
import Mathlib.Tactic.Linarith

/-!
# The skew potential in (FI5)

III.7C.1 of `main.tex`. Both negative charges are bounded
above before multiplication by their nonnegative weights.
-/

public section

namespace HarmonicMap

/-- The uniform lower bound for the skew potential including the mean charge. -/
theorem self_mi_fi5 {p r ν ζ : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hν : 0 ≤ ν) (hζ : 0 ≤ ζ) (u g N : ℝ) :
    25.7 - u - 645 * ν - (17800 / 7) * ζ - (460 / 7) * g * N ≤
      selfMISkew p u g ν ζ N r := by
  obtain ⟨h, hP, hS⟩ := self_mi_skew hp hp' hr hr'
  unfold selfMISkew
  linarith only [h, mul_le_mul_of_nonneg_left hP hν, mul_le_mul_of_nonneg_left hS hζ]

end HarmonicMap
