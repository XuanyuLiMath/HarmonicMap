module

public import HarmonicMap.SixSphere.SelfG15Scalar

/-!
# The displacement tangent in (3A.1)

III.3A.1, `main.tex` lines 11865–11885. The argument for (G15b) is
affine in its retained masses. Apply it to the full even cost and mean,
then restore the original normalization.
-/

public section

namespace HarmonicMap

/-- The tangent applied to the retained cost, in unnormalized variables. -/
theorem self_de_tangent {s t z d v ℓ R r C b B L : ℝ}
    (hs : 0 < s) (ht : t = s * z) (hz : 0 < z) (hz' : z ≤ 0.388)
    (hd : 0 ≤ d) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hv : v = d - (1 - ℓ) ^ 2 / 6) (hv₀ : 0 ≤ v)
    (hR : 0.72 * v + 0.392 * ℓ ≤ d * R)
    (hB : t * b = B) (hC : t * C = L)
    (hj : 2.72 / (1 - 0.2407 * z) - 2.6652 - 0.0141 * z - 0.0489 * d +
      (-0.6605 + 0.308 * (21 * d / (9 + 23 * d)) + 0.098 * R) * d / z +
      0.70 * r + C + (4.94 + 17.11 * v + 3.54 * ℓ) * b ≤ 0) :
    (4.94 + 17.11 * v + 3.54 * ℓ) * B + L + 0.70 * (t * r) ≤
      s * (0.096084 + z * (2.67335 + 0.0141 * z - 2.72 / (1 - 0.2407 * z))) +
        0.467 * s * v - 0.202 * (s * ℓ) := by
  have h := self_g_fifteen_b (r := r) (U := 0) (E := 0)
    (q := 2 * (C + (4.94 + 17.11 * v + 3.54 * ℓ) * b))
    hz hz' hd hl hl' hv hv₀ hR (by linarith only [hj])
  rw [← hB, ← hC, ht]
  linarith only [mul_le_mul_of_nonneg_left h hs.le]

end HarmonicMap
