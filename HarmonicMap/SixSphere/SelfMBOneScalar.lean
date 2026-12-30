module

public import HarmonicMap.SixSphere.SelfG15Scalar
public import HarmonicMap.SixSphere.SelfG17Bounds

/-!
# The joint comparison before mean absorption

III.1.25, `main.tex` lines 10039–10086. The proof of (G15a) is
linear in the odd excess. Use it with a shift to keep the mixed term,
then combine with (G15b) and complete the square at the center of (RB).
-/

public section

namespace HarmonicMap

private theorem mb_square {Q B z : ℝ} (hQ : 0 ≤ Q) (hB : 0 ≤ B) :
    (0.80 * Q - 5.373 * B) * (z - 0.248021 / 0.9598) ≤
      0.4799 * (z - 0.248021 / 0.9598) ^ 2 +
        0.334 * Q ^ 2 - 4.47 * Q * B + 15.06 * B ^ 2 := by
  linarith only [sq_nonneg (0.9598 * (z - 0.248021 / 0.9598) - (0.80 * Q - 5.373 * B)),
    sq_nonneg Q, sq_nonneg B, mul_nonneg hQ hB]

/-- The lower cost in the uncompleted mean comparison (MB1). -/
theorem self_mb_one_scalar {z d v ℓ θ q U E r : ℝ} (hz : 0 < z) (hz' : z ≤ 0.388)
    (hd : 0 ≤ d) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hv : v = d - (1 - ℓ) ^ 2 / 6)
    (hv₀ : 0 ≤ v) (hq : 0 ≤ q) (he : 0 ≤ E) (hr : 0 ≤ r)
    (hθ : q ≠ 0 → 1 / 6 + 0.78 * ℓ - 0.316 * v ≤ θ)
    (hb :
      -0.467 * v + 0.202 * ℓ + 0.50 * (z * q) + 2 * (z * U) + 3.7 * (z * E) +
        0.70 * z * r ≤ (2.67335 + 0.0141 * z - 2.72 / (1 - 0.2407 * z)) * z + 0.096084)
    (hj : 1.60 / (1 - 0.2407 * z) - 1.8731 - 0.00771 * z - 0.0374 * d - 0.090 * v +
      ((0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d + 0.421 * v + 0.077 * ℓ) / z +
      ((0.83 - 0.28 * Real.sqrt (v / 0.059) + 3.1 * (θ - 0.147) +
        0.80 * (0.388 - z)) * q + 0.80 * U + 0.247 * q +
        (11.36 + 5.373 * (z - 0.248021 / 0.9598) - 28.07 * (z * q) +
          28.04 * (z * E) - 0.592) * E + 0.10 * r -
        2.35 * Real.sqrt (E * (q + U))) ≤ 0) :
    let Q := z * q
    let B := z * E
    let W := z * U
    0.43 * v + 0.063 * ℓ + (1.32 - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * Q +
      (11.36 - 23.60 * Q + 12.98 * B) * B + 1.12 * W - 0.334 * Q ^ 2 -
      2.35 * Real.sqrt (B * (Q + W)) < 0.03856 := by
  let r' := r + 10 * (0.247 * q +
    (11.36 + 5.373 * (z - 0.248021 / 0.9598) - 28.07 * (z * q) +
      28.04 * (z * E) - 0.592 - 3.2) * E - 2.35 * Real.sqrt (E * (q + U)))
  have ha := self_g_fifteen_a (U := U) (E := E) (r := r') hz hz' hd hl hl' hv hv₀ hq hθ
    (by unfold r'; linarith only [hj])
  have hs : Real.sqrt (z * E * (z * q + z * U)) = z * Real.sqrt (E * (q + U)) := by
    rw [show z * E * (z * q + z * U) = z ^ 2 * (E * (q + U)) by ring,
      Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]
  have hQ := mul_nonneg hz.le hq
  have hB := mul_nonneg hz.le he
  have hR := self_g_seventeen_bounds hz.le hz'
  have hsq := mb_square (z := z) hQ hB
  dsimp only
  rw [hs]
  unfold r' at ha
  simp only [div_eq_mul_inv] at ha hb hR hsq
  linarith only [ha, hb, hR, hsq, hQ, hz, hl, hv₀, sq_nonneg z, mul_nonneg hz.le hr]

end HarmonicMap
