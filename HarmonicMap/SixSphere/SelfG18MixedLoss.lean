module

public import HarmonicMap.SixSphere.SelfG18Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The mixed degree-two and degree-four terms in (G18)

III.1.26, `main.tex` lines 10208–10239. Bound the scalar and partial-swap
pairings by the same geometric mean of the two masses. A single square
completion absorbs the sum even when either mass vanishes.
-/

public section

namespace HarmonicMap

/-- Stated once for its uses here and in `SelfG12DegreeTwo`, `SelfG15DegreeTwo`. -/
theorem self_eighteen_mixed_square {q p K : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hK : 0 < K) (A : ℝ) :
    A * Real.sqrt (q * p) ≤ A ^ 2 / (4 * K) * q + K * p := by
  have h := sq_nonneg (A * Real.sqrt q - 2 * K * Real.sqrt p)
  rw [sub_sq, mul_pow, mul_pow (2 * K), Real.sq_sqrt hq, Real.sq_sqrt hp] at h
  rw [Real.sqrt_mul hq, div_mul_eq_mul_div, ← sub_le_iff_le_add,
    le_div_iff₀ (by positivity)]
  linarith only [h]

/-- The mixed input retains the coefficient in (G18) after both adjacent pairings. -/
theorem self_g_eighteen_mixed_loss {q p H r b ℓ a c : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p)
    (hH : 0.5166 ≤ H) (hH' : H ≤ 0.572) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hl : 0 ≤ ℓ) (hr : -0.587 * b ≤ r) (hr' : r ≤ 0.587)
    (ha : a ^ 2 ≤ q * p * (0.0472 + 0.0182 * (r + 0.587))) (hc : c ^ 2 ≤ 0.882 * q * p) :
    let θ := (7 / 6 + 5 * ℓ / 6 + r) / 2
    (4.41 - 2.19 * b + 2.84 * ℓ) * q + (2.16 + 21.182886) * a + 0.893 * b * (22 / 18 * c) ≤
      (7.029 - 10 * H + 6.887 * θ + 0.061047 * (4 / 11) * (1 - θ) +
        (13 / 44) * 0.30 * 10 * (2 / 11) * r - 0.217) * q + (12 * H + 5.1) * p := by
  intro θ
  let ν := 0.0472 + 0.0182 * (r + 0.587)
  let A := 23.35 * Real.sqrt ν + 1.026 * b
  have hn := mul_nonneg hq hp
  have ha' : a ≤ Real.sqrt ν * Real.sqrt (q * p) := by
    rw [mul_comm, ← Real.sqrt_mul hn]
    exact Real.le_sqrt_of_sq_le ha
  have hc' : 0.893 * (22 / 18 * c) ≤ 1.026 * Real.sqrt (q * p) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (1.026 : ℝ), Real.sq_sqrt hn]
    linarith only [hc, hn]
  have hsum : (2.16 + 21.182886) * a + 0.893 * b * (22 / 18 * c) ≤
      A * Real.sqrt (q * p) := by
    unfold A
    linarith only [ha', mul_le_mul_of_nonneg_left hc' hb,
      mul_nonneg (Real.sqrt_nonneg ν) (Real.sqrt_nonneg (q * p))]
  have hK : 0 < 12 * H + 5.1 := by linarith only [hH]
  have hs := hsum.trans (self_eighteen_mixed_square hq hp hK A)
  have h := self_g_eighteen_loss hH hH' hb hb' hl hr hr'
  dsimp only at h
  unfold A ν at hs
  unfold θ
  linarith only [hs, mul_le_mul_of_nonneg_right h hq]

end HarmonicMap
