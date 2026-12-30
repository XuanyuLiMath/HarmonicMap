module

public import HarmonicMap.Defs.SelfOS
import HarmonicMap.SixSphere.SelfOSCoeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The extra symmetric coefficient in (OS)

III.5F.1 of `main.tex`. Shift the radial derivative by half the height.
Young's inequality with factors 1.05 and 21 then separates the costs
of the two coefficient vectors.
-/

public section

namespace HarmonicMap

private theorem os_extra_cost (b v d f y : ℝ)
    (hc : (b ^ 2 + v ^ 2 / 14) / 144 ≤ 170)
    (hd : (d ^ 2 + 32 ^ 2 / 14) / 144 ≤ 10.55) :
    0.009 / 144 * ((b * f + d * y) ^ 2 + (v * f + 32 * y) ^ 2 / 14) ≤
      1.73 * f ^ 2 + 2.4 * y ^ 2 := by
  have hy (u w : ℝ) : (u + w) ^ 2 ≤ 1.05 * u ^ 2 + 21 * w ^ 2 := by
    linarith only [sq_nonneg (u - 20 * w)]
  linarith only [hy (b * f) (d * y), hy (v * f) (32 * y),
    mul_le_mul_of_nonneg_right hc (sq_nonneg f), mul_le_mul_of_nonneg_right hd (sq_nonneg y),
    sq_nonneg f, sq_nonneg y]

/-- The two shifted squares pay for the additional 0.009g of the symmetric row. -/
theorem self_os_extra {t r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (ht : r ^ 2 = 1 - t ^ 2)
    (f K : ℝ) :
    let Y := K - t * f
    let b := selfOSCB r * f + 2 * (19 - 6 * r ^ 2) * t * Y
    let v := selfOSCV r * f + 32 * t * Y
    0.009 / 144 * (b ^ 2 + v ^ 2 / 14) ≤ 1.73 * f ^ 2 + 2.4 * (t * (K + 0.5 * t * f)) ^ 2 := by
  intro Y b v
  let y := t * (K + 0.5 * t * f)
  let s := r ^ 2
  let Cb := 109.2275 + 56.813025 * s - 319.43935 * s ^ 2 + 0.406725 * s ^ 3
  let Cv := -49.6 + 59.28375 * s - 83.72075 * s ^ 2 - 0.2805 * s ^ 3
  have he : t * Y = y - 1.5 * (1 - s) * f := by
    unfold Y y s
    rw [ht]
    ring
  have hb : b = Cb * f + 2 * (19 - 6 * s) * y := by
    unfold b
    rw [mul_assoc _ t Y, he]
    unfold selfOSCB Cb s
    ring
  have hv : v = Cv * f + 32 * y := by
    unfold v
    rw [mul_assoc _ t Y, he]
    unfold selfOSCV Cv s
    ring
  rw [hb, hv]
  obtain ⟨hc, hd, -⟩ := self_os_coeff hr hr'
  exact os_extra_cost Cb Cv (2 * (19 - 6 * s)) f y hc hd

end HarmonicMap
