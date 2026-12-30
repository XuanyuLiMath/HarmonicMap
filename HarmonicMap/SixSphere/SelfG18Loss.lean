module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The mixed quadratic coefficient in (G18)

III.1.26, `main.tex` lines 10199–10240. Complete the square with
weight five in the mixed numerator, using the chord in the rotation
weight. Clear the positive denominator to bound the loss by an affine
function of the height, the rotation weight and the mean deviation.
-/

public section

namespace HarmonicMap

private theorem eighteen_numerator {t b : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let ν := 0.0472 + 0.0182 * t
    (23.35 * Real.sqrt ν + 1.026 * b) ^ 2 ≤
      37.2 - 11.46 * (1 - b) + 12 * t := by
  intro ν
  have hν : 0 ≤ ν := by unfold ν; linarith only [ht]
  have h := mul_nonneg hb (sq_nonneg (23.35 * Real.sqrt ν - 5 * 1.026))
  have he := Real.sq_sqrt hν
  have he' := congrArg (b * ·) he
  unfold ν at h he he' ⊢
  linarith only [h, he, he', ht, hb', mul_nonneg hb (sub_nonneg.mpr hb'),
    mul_nonneg (sub_nonneg.mpr hb') ht]

private theorem eighteen_adjacent {H t b : ℝ} (hH : 0.5166 ≤ H) (hH' : H ≤ 0.572)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1.174) :
    (23.35 * Real.sqrt (0.0472 + 0.0182 * t) + 1.026 * b) ^ 2 / (4 * (12 * H + 5.1)) ≤
      0.778 - 0.239 * (1 - b) + 0.251 * t + 2 * (0.572 - H) := by
  rw [div_le_iff₀ (by linarith only [hH])]
  refine (eighteen_numerator ht hb hb').trans ?_
  have h := sub_nonneg.mpr hH'
  linarith only [hH', ht, hb', mul_nonneg h (sub_nonneg.mpr hH),
    mul_nonneg h (sub_nonneg.mpr hb'), mul_nonneg h (sub_nonneg.mpr ht')]

/-- The degree-two coefficient on the mixed input after paying for the
scalar and partial-swap terms in degree four. -/
theorem self_g_eighteen_loss {H r b ℓ : ℝ} (hH : 0.5166 ≤ H) (hH' : H ≤ 0.572)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hl : 0 ≤ ℓ) (hr : -0.587 * b ≤ r) (hr' : r ≤ 0.587) :
    let θ := (7 / 6 + 5 * ℓ / 6 + r) / 2
    let ν := 0.0472 + 0.0182 * (r + 0.587)
    4.41 - 2.19 * b + 2.84 * ℓ +
      (23.35 * Real.sqrt ν + 1.026 * b) ^ 2 / (4 * (12 * H + 5.1)) ≤
      7.029 - 10 * H + 6.887 * θ + 0.061047 * (4 / 11) * (1 - θ) +
        (13 / 44) * 0.30 * 10 * (2 / 11) * r - 0.217 := by
  intro θ ν
  have ht : 0 ≤ r + 0.587 := by linarith only [hr, hb']
  have h := eighteen_adjacent hH hH' hb hb' ht (by linarith only [hr'])
  have hbase : 4.41 - 2.19 * b + 2.84 * ℓ ≤
      2.22 + 3.33 * (r + 0.587) + 2.84 * ℓ + 0.239 * (1 - b) := by
    linarith only [hr, hb']
  unfold θ ν
  linarith only [h, hbase, hH', ht, hl]

end HarmonicMap
