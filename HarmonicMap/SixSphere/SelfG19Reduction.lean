module

public import HarmonicMap.SixSphere.SelfG19Reserve
public import HarmonicMap.SixSphere.SelfG19Scalar
public import HarmonicMap.SixSphere.SelfG19Coefficients

/-!
# Completing the joint estimate

III.1.27, `main.tex` lines 10333–10410. Use the tangent at .33 on the
mean coefficient, the projection bound for degree two and the signed
correction for the six-axis rotation.
-/

public section

namespace HarmonicMap

private theorem nineteen_mean {z B Q : ℝ} (hz : z ≤ 0.388) (hB : 0 ≤ B) :
    (7.088 + 5.913 * (z - 0.33) - 28.07 * Q + 27.39 * B) * B ≤
      (9.896 + 3.438 * z + 3.75 * z ^ 2 - 28.07 * Q + 28.04 * B - 4.267) * B -
        0.0177 * (z + 6 * B) ^ 2 + 0.0177 * z ^ 2 := by
  linarith only [self_g_nineteen_reserve_split hz hB, hB, sq_nonneg B,
    mul_nonneg (sq_nonneg (z - 0.33)) hB]

/-- The scalar reduction of (G19), including zero quadratic mass. -/
theorem self_g_nineteen_reduction {z d v ℓ e q U θ P Z : ℝ}
    (hz : 0 < z) (hz' : z ≤ 0.388) (hd : 0 ≤ d) (hd' : d ≤ 0.226)
    (hv : v = d - (1 - ℓ) ^ 2 / 6) (hv₀ : 0 ≤ v) (hv' : v ≤ 0.059)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hB : 0 ≤ z * e) (hB' : z * e ≤ 0.010)
    (hQ : 0 ≤ z * q) (hQ' : z * q ≤ 0.044 - 0.29 * v)
    (hP : P ≤ z * q) (hZ : Z = z * (1 + 6 * e))
    (hθ : (0.247 + 0.70 * ℓ) * (z * q) - 0.105 * P ≤ θ * (z * q)) :
    let A := (0.4226 + 0.0075 + 0.43 * (1 - 2.51 * v - 0.8518)) * v + 0.0772 * ℓ
    let C := (0.846 - 0.270 * Real.sqrt (v / 0.059) + 3.1 * (θ - 0.147) +
      0.80 * (0.388 - z)) * q + 0.885 * U
    let M := 9.896 + 3.438 * z + 3.75 * z ^ 2 - 28.07 * (z * q) + 28.04 * (z * e)
    (0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d - 0.0374 * z * (d - 1 / 6) +
      z * (A / z - 0.0675 * (1 - 2.51 * v) * v + C - 0.085 * q - 0.085 * U +
        (M - 4.267) * e - 0.0177 * Z * (1 + 6 * e)) ≤
      z * (1.87155 + 0.00771 * z - 1.60 / (1 - 0.2407 * z)) →
    0.545 * v + 0.024 * ℓ + 6.45 * (z * e) + (0.50 + 2.17 * ℓ) * P +
      0.80 * (z * q - P + z * U) < 0.03394 := by
  intro A C M h
  have hc := self_g_nineteen_coefficients hz.le hz' hd hd' hv hv₀ hv' hl hl' le_rfl
  have hm := nineteen_mean (Q := z * q) hz' hB
  have hr := self_g_nineteen_rhs hz.le hz'
  apply self_g_nineteen_scalar (z := z) hv₀ hv' hl hB hB' hQ hQ' hP
  rw [hZ] at h
  have he := mul_div_cancel₀ A hz.ne'
  unfold A C M at h
  unfold A at he
  linarith only [hc, hm, hr, h, he, hθ]

end HarmonicMap
