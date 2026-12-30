module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact projection of the corrected trace off the identity field

III.1.13, `main.tex` lines 7589–7600 and 7682–7698. The mixed
term with the mean and the square of the signed sum are kept.
-/

open scoped Real

public section

namespace HarmonicMap

/-- The scalar shift calculation in the normalization of (GC).
`L` and `Q` are the summed linear and quadratic diagonal coefficients,
`I` the current contribution and `P` the exterior increment. -/
theorem self_z_shift {s t p a c j Y B Z Df H H' S r J L Q I P : ℝ} (hs : 0 < s)
    (ht : 0 < t) (hp : 0 < p) (hDf : 0 < Df)
    (hH : H' = H + 2 * L + Q + I - 26.25 * P)
    (h : 0 ≤ H' + 2 * (c / √s) * (31.25 * (a * j + J)) + (c / √s) ^ 2 * (6.25 * (B + 5 * Y))
      - (13.5 * √s + 37.5 * (c / √s) * B + r * √s * S) ^ 2 / p - Z / (7 * Df)) :
    let d₀ := 13.5 * s / p
    let MR := 2 * c * (37.5 * d₀ * B - 31.25 * a * √s * j)
      - c ^ 2 * (6.25 * (B + 5 * Y - 225 * B ^ 2 / p))
    let MZ := 2 * c * (37.5 * r * s * S * B / p - 31.25 * √s * J)
    let ZA := 2 * (r * d₀ * S - L) - Q - I + r ^ 2 * s * S ^ 2 / p
    MR / (s * t) + Z / (7 * Df * t) + MZ / (s * t) + (ZA + 26.25 * P) / t ≤
      (H - 13.5 ^ 2 * s / p) / t := by
  intro d₀ MR MZ ZA
  let C := H' + 2 * (c / √s) * (31.25 * (a * j + J)) + (c / √s) ^ 2 * (6.25 * (B + 5 * Y))
    - (13.5 * √s + 37.5 * (c / √s) * B + r * √s * S) ^ 2 / p - Z / (7 * Df)
  have he : H - 13.5 ^ 2 * s / p - (MR / s + Z / (7 * Df) + MZ / s + (ZA + 26.25 * P)) =
      C := by
    dsimp only [MR, MZ, ZA, d₀, C]
    rw [hH]
    have hs' : 0 < √s := Real.sqrt_pos.mpr hs
    generalize hρ : √s = ρ at *
    have hρ₂ : s = ρ ^ 2 := by rw [← hρ, Real.sq_sqrt hs.le]
    rw [hρ₂]
    field_simp
    ring
  rw [div_mul_eq_div_div MR, div_mul_eq_div_div Z, div_mul_eq_div_div MZ,
    ← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (sub_nonneg.mp ((show 0 ≤ C from h).trans he.ge)) ht.le

end HarmonicMap
