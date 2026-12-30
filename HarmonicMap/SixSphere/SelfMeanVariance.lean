module

public import HarmonicMap.SixSphere.SelfSeventhVariance

/-!
# Variance bound in the mean comparison

III.1.12, `main.tex` lines 7283–7285. Interpolate the bounds at radii
`0.90` and `1`, using the optimal centering at each endpoint.
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- Stated once for its uses here and in `SelfZVariance`. -/
theorem self_mean_variance_center (x : Fin 7 → ℝ) (r : ℝ) :
    ∃ c : ℝ, (∫ ξ, (firstLength x ξ ^ 2 - 2 * r * firstLength x ξ - c) ^ 2
      ∂(sphereMeasure 𝔼)) = lengthVariance x r := by
  let Y := fun ξ : sphere (0 : 𝔼) 1 => (firstLength x ξ - r) ^ 2
  let m := ∫ ξ, Y ξ ∂(sphereMeasure 𝔼)
  have hY : Continuous Y := ((continuous_firstLength x).sub continuous_const).pow 2
  have hi : Integrable Y (sphereMeasure 𝔼) := integrable_sphere_of_continuous 6 _ hY
  have hi2 : Integrable (fun ξ => Y ξ ^ 2) (sphereMeasure 𝔼) :=
    integrable_sphere_of_continuous 6 _ (hY.pow 2)
  have hi3 : Integrable (fun ξ => Y ξ ^ 2 - 2 * m * Y ξ) (sphereMeasure 𝔼) :=
    hi2.sub (hi.const_mul (2 * m))
  refine ⟨m - r ^ 2, ?_⟩
  have h (ξ : sphere (0 : 𝔼) 1) :
      (firstLength x ξ ^ 2 - 2 * r * firstLength x ξ - (m - r ^ 2)) ^ 2 =
        Y ξ ^ 2 - 2 * m * Y ξ + m ^ 2 := by unfold Y; ring
  simp_rw [h]
  rw [integral_add hi3 (integrable_const _),
    integral_sub hi2 (hi.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul]
  change _ = (∫ ξ, Y ξ ^ 2 ∂(sphereMeasure 𝔼)) - m ^ 2
  unfold m
  ring

/-- The variance estimate for comparison B with reduced mean cost. -/
theorem self_mean_variance {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 2.19) (hd : spread x ≤ 0.335)
    (r : ℝ) (hr : 0.92 ≤ r) (hr' : r ≤ 1) :
    lengthVariance x r ≤ 0.0134 * spread x := by
  let θ := 10 * r - 9
  have hθ : 0.2 ≤ θ := by unfold θ; linarith only [hr]
  have hθ0 : 0 ≤ θ := by linarith only [hθ]
  have hθ1 : θ ≤ 1 := by unfold θ; linarith only [hr']
  have hreq : r = (1 - θ) * 0.90 + θ * 1 := by unfold θ; ring
  obtain ⟨c₀, hc₀⟩ := self_mean_variance_center x 0.90
  obtain ⟨c₁, hc₁⟩ := self_mean_variance_center x 1
  have hi := lengthVariance_le_interpolate x (c0 := c₀) (c1 := c₁) hθ0 hθ1 hreq
  rw [hc₀, hc₁] at hi
  have hl := self_seventh_variance hx hsum hX (hd.trans (by norm_num)) 0.90 le_rfl (by norm_num)
  have hu := self_lengthVariance_one_le_small hx hsum (hd.trans (by norm_num))
  linarith only [hi, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hθ1),
    mul_le_mul_of_nonneg_left hu hθ0, mul_le_mul_of_nonneg_right hθ (spread_nonneg x)]

end HarmonicMap
