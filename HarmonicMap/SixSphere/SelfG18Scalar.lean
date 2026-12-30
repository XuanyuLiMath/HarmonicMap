module

public import HarmonicMap.SixSphere.SelfG15Scalar
public import HarmonicMap.SixSphere.SelfG17Bounds

/-!
# Returning the localized comparison to unnormalized masses

III.1.26, `main.tex` lines 10141–10156 and 10231–10240.
Apply the scalar upper bound from (G17) with the two separate terms.
-/

public section

namespace HarmonicMap

/-- The scalar bound for a comparison with any degree-two contribution. -/
theorem self_g_eighteen_scalar {z d v ℓ C U E r : ℝ} (hz : 0 < z) (hz' : z ≤ 0.388)
    (hd : 0 ≤ d) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hv : v = d - (1 - ℓ) ^ 2 / 6) (hv₀ : 0 ≤ v) (hr : 0 ≤ r)
    (hj : 1.60 / (1 - 0.2407 * z) - 1.8731 - 0.00771 * z - 0.0374 * d - 0.090 * v +
      ((0.308 * (21 * d / (9 + 23 * d)) - 0.0066) * d + 0.421 * v + 0.077 * ℓ) / z +
      (C + 0.80 * U + 3.2 * E + 0.10 * r) ≤ 0) :
    0.507 * v + 0.0315 * ℓ + 3.2 * (z * E) + z * C + 0.80 * (z * U) < 0.03460 := by
  have h := self_g_fifteen_a (E := E) (r := r) (q := 0) (θ := 0) (U := U + 5 / 4 * C)
    hz hz' hd hl hl' hv hv₀ le_rfl (fun h => (h rfl).elim) (by linarith only [hj])
  linarith only [h, self_g_seventeen_a_bound hz.le hz', mul_nonneg hz.le hr]

/-- Separate the zonal, mixed and trace-free masses in the unscaled inequality. -/
theorem self_g_eighteen_unscale {s t v ℓ B b M Q W : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hl : 0 ≤ ℓ) (hb : 0 ≤ b)
    (h : 0.507 * v + 0.0315 * ℓ + 3.2 * (t / s * (B / t)) +
      t / s * ((0.55 + 2.41 * ℓ) * (Q / t - M / t) +
        (4.41 - 2.19 * Real.sqrt (v / 0.059) + 2.84 * ℓ) * (M / t)) +
      0.80 * (t / s * W) < 0.03460) :
    let A := 0.507 * s * v + 0.0315 * (s * ℓ) + 3.2 * B
    let D := (4.41 - 2.19 * Real.sqrt (v / 0.059) + 2.84 * ℓ) * M +
      (0.55 + 2.41 * ℓ) * (Q - (3 / 16 * b) - M) + 0.80 * (t * W)
    A + (0.55 + 2.41 * ℓ) * (3 / 16 * b) + D < 0.03460 * s ∧
      A + (0.103 + 0.451 * ℓ) * b + D < 0.03460 * s := by
  intro A D
  have hm := mul_lt_mul_of_pos_right h hs
  have ha : A + (0.55 + 2.41 * ℓ) * (3 / 16 * b) + D < 0.03460 * s := by
    unfold A D
    convert hm using 1
    field_simp
    ring
  exact ⟨ha, by linarith only [ha, hb, mul_nonneg hl hb]⟩

end HarmonicMap
