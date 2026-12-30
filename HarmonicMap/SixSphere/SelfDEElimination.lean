module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Scalar bounds for the even-degree elimination in (DE)

III.3A.1, `main.tex` lines 11817–11821 and 11891–11910. After clearing
the positive denominator the comparison is affine in the concentration
and concave quadratic in the height.
-/

public section

namespace HarmonicMap

/-- The coupling constant between degrees two and four lies in the stated interval. -/
theorem self_de_constants :
    let G := (0.8782093 : ℝ)
    let J := 0.95 * (2.16 + 16 * G + 52.5 * 0.236708 + 2 * 2.2459176)
    31.47 < J ∧ J < 31.48 := by
  norm_num

/-- The degree-two coefficient retained for the seventh column after elimination. -/
theorem self_de_elimination {H θ : ℝ} (hl : 0.9045 ≤ H) (hh : H ≤ 0.995)
    (hθ : 0.147 ≤ θ) :
    0.82 < 10.927 - 10 * H + 6.47 * θ - 275 * (0.0582 + 0.135 * θ) / (12 * H + 7.5) := by
  have hp : 0 < 12 * H + 7.5 := by linarith only [hl]
  rw [lt_sub_comm, div_lt_iff₀ hp]
  linarith only [hh, hθ, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh),
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hθ)]

end HarmonicMap
