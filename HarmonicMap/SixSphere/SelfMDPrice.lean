module

public import HarmonicMap.Defs.SelfMC
import HarmonicMap.SixSphere.SelfLUPrices

/-!
# Combining the four estimates for the varying source

III.6B.3 of `main.tex`. Apply the nonnegative weights of (EV7) to
the four rows obtained by grouping the six terms of (6B.4).
-/

public section

namespace HarmonicMap

/-- The weighted sum respects the upper bounds on the four rows of (EV7). -/
theorem self_md_price {w y z n H S A T N R h s r k : ℝ} (hw : 1 < w)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hn : 0 ≤ n) (hh : 5 / 36 * H ≤ h)
    (hs : 1 / 144 * S ≤ s) (hr : 3 / 16 * A + 1 / 24 * T ≤ r)
    (hk : 1 / 60 * N + 0.30 * R ≤ k) :
    let u := w / (w - 1)
    let v := 5 * u / (5 * u - 3)
    selfMCPrice w y z n H S A T N R ≤ w * y * h + u * y * s + z * r + v * n * k := by
  intro u v
  obtain ⟨hw₀, hu, hv⟩ := self_lu_uv hw
  have hu₀ : 0 ≤ u := zero_le_one.trans hu.le
  have hv₀ : 0 ≤ v := zero_le_one.trans hv.le
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hh (mul_nonneg hw₀.le hy))
    (mul_le_mul_of_nonneg_left hs (mul_nonneg hu₀ hy)))
    (mul_le_mul_of_nonneg_left hr hz))
    (mul_le_mul_of_nonneg_left hk (mul_nonneg hv₀ hn))

end HarmonicMap
